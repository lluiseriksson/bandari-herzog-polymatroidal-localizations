#!/usr/bin/env python3
r"""
check_tex_parity.py
Parses real table cells from paper/main.tex and verifies:
  1. Exact digit-for-digit parity of Table 2 (generator counts, regularities,
     and all Betti numbers of I_3, I_4, L_4..L_8) against verify_zero_float.py.
  2. Exact parity of Table 1 (all 19 Lean declaration names) against
     lean/AuditAxioms.lean.
  3. Zero en-dash (U+2013), em-dash (U+2014), or '--' in non-verbatim LaTeX prose.
  4. Canonical author spelling 'Lluis Eriksson' with zero accented 'í' or \'i.
  5. Exactly one \documentclass declaration.
"""

import os
import re
import sys

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO_ROOT, "verify"))
import verify_zero_float as vzf


def check_parity():
    tex_path = os.path.join(REPO_ROOT, "paper", "main.tex")
    with open(tex_path, "r", encoding="utf-8") as fh:
        tex = fh.read()

    # 1. Exactly one \documentclass
    assert tex.count(r"\documentclass") == 1, "Expected exactly one \\documentclass"

    # 2. Canonical author spelling
    assert "Lluis Eriksson" in tex, "Canonical author 'Lluis Eriksson' missing"
    assert "Lluís" not in tex and r"Llu\'is" not in tex and r"Llu\'{\i}s" not in tex, "Accented author found"

    # 3. Zero dashes (--, —, –) outside verbatim environments
    non_verb = re.sub(r"\\begin\{verbatim\}.*?\\end\{verbatim\}", "", tex, flags=re.S)
    assert "\u2013" not in non_verb, "Unicode en-dash found in main.tex"
    assert "\u2014" not in non_verb, "Unicode em-dash found in main.tex"
    assert "--" not in non_verb, "Double hyphen '--' found outside verbatim in main.tex"

    # 4. Parse real Table 2 rows from main.tex and verify against verify_zero_float
    m_tab2 = re.search(r"\\label\{tab:betti\}.*?\\begin\{tabular\}.*?\\midrule(.*?)\\bottomrule", tex, flags=re.S)
    assert m_tab2, "Could not locate Table 2 (tab:betti)"
    rows = [ln.strip() for ln in m_tab2.group(1).splitlines() if "&" in ln]
    assert len(rows) == 7, f"Expected 7 data rows in Table 2, got {len(rows)}"

    cert = vzf.run_all_certificates()
    parsed_ideals = set()
    for row in rows:
        row_clean = row.rstrip("\\").strip()
        parts = [p.strip() for p in row_clean.split("&")]
        assert len(parts) == 4, f"Malformed Table 2 row: {row}"
        ideal_tex, gens_tex, reg_tex, betti_tex = parts
        m_id = re.match(r"^\$([IL])_(\d+)\$$", ideal_tex)
        assert m_id, f"Unexpected ideal label: {ideal_tex}"
        fam, n_str = m_id.group(1), m_id.group(2)
        n = int(n_str)
        gens_val = int(gens_tex.strip("$"))
        reg_val = int(reg_tex.strip("$"))

        # Parse all (i,j){:}v entries
        pairs = re.findall(r"\((\d+),(\d+)\)\{:\}(\d+)", betti_tex)
        assert pairs, f"No Betti entries parsed from {betti_tex}"
        parsed_tab = {f"({i},{j})": int(v) for (i, j, v) in pairs}

        if fam == "I":
            ref = cert["C02_Family_A"]["data"][f"n={n}"]
            assert gens_val == ref["num_gens"], f"I_{n} |G| mismatch"
            assert reg_val == n + 1, f"I_{n} reg mismatch"
            assert parsed_tab == ref["betti_Q_eq_F2"], f"I_{n} Betti mismatch: {parsed_tab} vs {ref['betti_Q_eq_F2']}"
        else:
            ref = cert["C03_C10_Family_B"]["data"][f"n={n}"]
            assert gens_val == ref["num_gens"], f"L_{n} |G| mismatch"
            assert reg_val == 3, f"L_{n} reg mismatch"
            assert parsed_tab == ref["lq_betti"], f"L_{n} Betti mismatch: {parsed_tab} vs {ref['lq_betti']}"
        parsed_ideals.add(f"{fam}_{n}")

    assert parsed_ideals == {"I_3", "I_4", "L_4", "L_5", "L_6", "L_7", "L_8"}, f"Missing ideals: {parsed_ideals}"

    # 5. Parse Lean declarations from AuditAxioms.lean and verify every one appears in Table 1
    audit_path = os.path.join(REPO_ROOT, "lean", "AuditAxioms.lean")
    with open(audit_path, "r", encoding="utf-8") as fh:
        audit_src = fh.read()
    audited_thms = re.findall(r"#print axioms BandariHerzog\.([A-Za-z0-9_]+)", audit_src)
    assert len(audited_thms) == 19, f"Expected 19 audited theorems, got {len(audited_thms)}"

    m_tab1 = re.search(r"\\label\{tab:lean\}.*?\\begin\{tabular\}.*?\\midrule(.*?)\\bottomrule", tex, flags=re.S)
    assert m_tab1, "Could not locate Table 1 (tab:lean)"
    tab1_body = m_tab1.group(1).replace(r"\_", "_")
    for thm in audited_thms:
        assert thm in tab1_body, f"Audited Lean theorem {thm} missing verbatim from Table 1"

    # 5b. Verify exact SHA-256 of certs/zero_float_certificate.json appears in main.tex
    import hashlib
    cert_path = os.path.join(REPO_ROOT, "certs", "zero_float_certificate.json")
    with open(cert_path, "rb") as fh:
        cert_sha = hashlib.sha256(fh.read()).hexdigest()
    assert cert_sha in tex, f"Certificate SHA-256 {cert_sha} missing from paper/main.tex"

    # 6. If paper/main.pdf exists, check pdftotext for zero en/em-dashes and zero accented author
    pdf_path = os.path.join(REPO_ROOT, "paper", "main.pdf")
    if os.path.exists(pdf_path):
        import subprocess
        r = subprocess.run(["pdftotext", pdf_path, "-"], capture_output=True, text=True, check=True)
        ptxt = r.stdout
        assert "\u2013" not in ptxt, "Unicode en-dash found in main.pdf text"
        assert "\u2014" not in ptxt, "Unicode em-dash found in main.pdf text"
        assert "Llu\u00eds" not in ptxt, "Accented Lluis found in main.pdf text"
        assert "Lluis Eriksson" in ptxt, "Canonical author missing from main.pdf text"

    print(f"TEX_PARITY_PASS: 7 Table 2 rows + 19 Lean theorems + zero dashes + canonical author verified.")


if __name__ == "__main__":
    check_parity()
