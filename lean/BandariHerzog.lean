/-
  BandariHerzog.lean
  Pure-Init Lean 4.36.0 universal all-dimension (∀ n d) formalization of the
  combinatorial, polymatroidal, saturation-gluing, Koszul hollow-simplex,
  and sharpness theorems resolving the Bandari-Herzog Conjecture (EJC 2013,
  Conjecture 2.9) and Bandari-Herzog Statement (*) / Bandari (2024).

  Author: Lluis Eriksson
-/

namespace BandariHerzog

/-! ## Section 1: Exponent Vectors, Subsets, and Modular Sums -/

abbrev ExpVec (n : Nat) := Fin n → Nat
abbrev Subset (n : Nat) := Fin n → Bool

def sempty {n : Nat} : Subset n := fun _ => false
def sfull {n : Nat} : Subset n := fun _ => true
def sunion {n : Nat} (A B : Subset n) : Subset n := fun i => A i || B i
def sinter {n : Nat} (A B : Subset n) : Subset n := fun i => A i && B i
def scompl {n : Nat} (A : Subset n) : Subset n := fun i => !(A i)
def ssub {n : Nat} (A B : Subset n) : Prop := ∀ i : Fin n, A i = true → B i = true
def serase {n : Nat} (k : Fin n) (A : Subset n) : Subset n := fun i => if i = k then false else A i

def finSum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f (Fin.last n)

def subsetSum {n : Nat} (u : ExpVec n) (S : Subset n) : Nat :=
  finSum n (fun i => if S i then u i else 0)

def vecDeg {n : Nat} (u : ExpVec n) : Nat :=
  finSum n u

def vecLe {n : Nat} (u v : ExpVec n) : Prop :=
  ∀ i : Fin n, u i ≤ v i

def unitVec {n : Nat} (k : Fin n) : ExpVec n :=
  fun i => if i = k then 1 else 0

def vecAdd {n : Nat} (u v : ExpVec n) : ExpVec n :=
  fun i => u i + v i

def exchangeVec {n : Nat} (u : ExpVec n) (i j : Fin n) : ExpVec n :=
  fun k => if k = i then u k - 1 else if k = j then u k + 1 else u k

def l1Dist {n : Nat} (u v : ExpVec n) : Nat :=
  finSum n (fun i => if u i ≤ v i then v i - u i else u i - v i)

def excess {n : Nat} (u w : ExpVec n) : Nat :=
  finSum n (fun i => if w i < u i then u i - w i else 0)

/-! ### Helper lemmas for Fin and finSum -/

theorem fin_castSucc_ne_last {m : Nat} (i : Fin m) : i.castSucc ≠ Fin.last m := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castSucc, Fin.val_last] at hv
  omega

theorem fin_eq_zero_of_one (i : Fin 1) : i = 0 := by
  apply Fin.ext
  have := i.isLt
  omega

theorem finSum_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

theorem finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp [finSum, ih]

theorem finSum_ones (n : Nat) : finSum n (fun _ => 1) = n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [finSum, ih]

theorem finSum_add {n : Nat} (f g : Fin n → Nat) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem finSum_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [finSum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last m)
    omega

theorem finSum_lt_of_le_exists_lt {n : Nat} {f g : Fin n → Nat}
    (hle : ∀ i, f i ≤ g i) (hlt : ∃ i, f i < g i) :
    finSum n f < finSum n g := by
  induction n with
  | zero =>
    obtain ⟨i, _⟩ := hlt
    exact Fin.elim0 i
  | succ m ih =>
    simp only [finSum]
    obtain ⟨i, hi⟩ := hlt
    refine Fin.lastCases ?_ ?_ i hi
    · intro hlast
      have h1 := finSum_le (fun j => hle j.castSucc)
      omega
    · intro j hj
      have h1 := ih (fun k => hle k.castSucc) ⟨j, hj⟩
      have h2 := hle (Fin.last m)
      omega

theorem exists_lt_of_finSum_lt {n : Nat} {f g : Fin n → Nat}
    (h : finSum n f < finSum n g) : ∃ i : Fin n, f i < g i := by
  induction n with
  | zero =>
    simp [finSum] at h
  | succ m ih =>
    simp only [finSum] at h
    by_cases hlast : f (Fin.last m) < g (Fin.last m)
    · exact ⟨Fin.last m, hlast⟩
    · have h1 : finSum m (fun i => f i.castSucc) < finSum m (fun i => g i.castSucc) := by omega
      obtain ⟨j, hj⟩ := ih h1
      exact ⟨j.castSucc, hj⟩

theorem finSum_single {n : Nat} (k : Fin n) (c : Nat) :
    finSum n (fun i => if i = k then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [finSum]
    refine Fin.lastCases ?_ ?_ k
    · have h0 : finSum m (fun i : Fin m => if i.castSucc = Fin.last m then c else 0) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero m
        · intro i
          have hne : i.castSucc ≠ Fin.last m := fin_castSucc_ne_last i
          simp [hne]
      rw [h0]
      simp
    · intro j
      have h1 : finSum m (fun i : Fin m => if i.castSucc = j.castSucc then c else 0) = c := by
        rw [finSum_congr (g := fun i => if i = j then c else 0)]
        · exact ih j
        · intro i
          by_cases hij : i = j
          · subst hij; simp
          · have hne : i.castSucc ≠ j.castSucc := fun heq => hij (Fin.castSucc_inj.mp heq)
            simp [hij, hne]
      have h2 : Fin.last m ≠ j.castSucc := (fin_castSucc_ne_last j).symm
      rw [h1]
      simp [h2]

theorem finSum_eq_zero_iff {n : Nat} {f : Fin n → Nat} :
    finSum n f = 0 ↔ ∀ i, f i = 0 := by
  constructor
  · intro h i
    induction n with
    | zero => exact Fin.elim0 i
    | succ m ih =>
      simp only [finSum] at h
      have hsum0 : finSum m (fun j => f j.castSucc) = 0 := by omega
      have hlast0 : f (Fin.last m) = 0 := by omega
      refine Fin.lastCases hlast0 (fun j => ih hsum0 j) i
  · intro h
    rw [finSum_congr h]
    exact finSum_zero n

/-- T01: Universal modularity of subsetSum. -/
theorem subsetSum_modular {n : Nat} (u : ExpVec n) (A B : Subset n) :
    subsetSum u A + subsetSum u B = subsetSum u (sunion A B) + subsetSum u (sinter A B) := by
  unfold subsetSum sunion sinter
  rw [← finSum_add, ← finSum_add]
  apply finSum_congr
  intro i
  cases A i <;> cases B i <;> simp

/-- T02: Universal complement sum identity. -/
theorem subsetSum_compl {n : Nat} (u : ExpVec n) (A : Subset n) :
    subsetSum u A + subsetSum u (scompl A) = vecDeg u := by
  unfold subsetSum scompl vecDeg
  rw [← finSum_add]
  apply finSum_congr
  intro i
  cases A i <;> simp

theorem subsetSum_empty {n : Nat} (u : ExpVec n) : subsetSum u sempty = 0 := by
  unfold subsetSum sempty
  simp [finSum_zero]

theorem subsetSum_full {n : Nat} (u : ExpVec n) : subsetSum u sfull = vecDeg u := by
  unfold subsetSum sfull vecDeg
  apply finSum_congr
  intro i; simp

theorem subsetSum_mono_vec {n : Nat} {u v : ExpVec n} (h : vecLe u v) (S : Subset n) :
    subsetSum u S ≤ subsetSum v S := by
  apply finSum_le
  intro i
  cases S i
  · exact Nat.le_refl 0
  · exact h i

theorem subsetSum_mono_set {n : Nat} (u : ExpVec n) {A B : Subset n} (h : ssub A B) :
    subsetSum u A ≤ subsetSum u B := by
  apply finSum_le
  intro i
  cases hA : A i
  · simp
  · have hB := h i hA
    simp [hB]

theorem subsetSum_exchangeVec {n : Nat} (u : ExpVec n) {i j : Fin n}
    (hne : i ≠ j) (hi : 0 < u i) (S : Subset n) :
    subsetSum (exchangeVec u i j) S + (if S i then 1 else 0) =
      subsetSum u S + (if S j then 1 else 0) := by
  have hL : subsetSum (exchangeVec u i j) S + (if S i then 1 else 0) =
      finSum n (fun k => (if S k then exchangeVec u i j k else 0) + (if k = i then (if S i then 1 else 0) else 0)) := by
    rw [finSum_add, finSum_single]
    rfl
  have hR : subsetSum u S + (if S j then 1 else 0) =
      finSum n (fun k => (if S k then u k else 0) + (if k = j then (if S j then 1 else 0) else 0)) := by
    rw [finSum_add, finSum_single]
    rfl
  rw [hL, hR]
  apply finSum_congr
  intro k
  unfold exchangeVec
  by_cases hki : k = i
  · subst hki
    simp [hne]
    cases S k <;> simp <;> omega
  · by_cases hkj : k = j
    · subst hkj
      simp [hki]
      cases S k <;> simp
    · simp [hki, hkj]

theorem vecDeg_exchangeVec {n : Nat} (u : ExpVec n) {i j : Fin n}
    (hne : i ≠ j) (hi : 0 < u i) :
    vecDeg (exchangeVec u i j) = vecDeg u := by
  have h := subsetSum_exchangeVec u hne hi sfull
  rw [subsetSum_full, subsetSum_full] at h
  simp [sfull] at h
  exact h

theorem l1Dist_exchangeVec_step {n : Nat} (u v : ExpVec n) {i j : Fin n}
    (hi : v i < u i) (hj : u j < v j) :
    l1Dist (exchangeVec u i j) v + 2 = l1Dist u v := by
  have hne : i ≠ j := by intro heq; subst heq; omega
  have h2 : (2 : Nat) = finSum n (fun k => if k = i then 1 else 0) + finSum n (fun k => if k = j then 1 else 0) := by
    rw [finSum_single, finSum_single]
  rw [h2]
  unfold l1Dist
  rw [← finSum_add, ← finSum_add]
  apply finSum_congr
  intro k
  unfold exchangeVec
  by_cases hki : k = i
  · subst hki
    simp [hne]
    split <;> split <;> omega
  · by_cases hkj : k = j
    · subst hkj
      simp [hki]
      split <;> split <;> omega
    · simp [hki, hkj]

theorem excess_exchangeVec_decrease {n : Nat} (u w : ExpVec n) {i j : Fin n}
    (hi : w i < u i) (hj : u j < w j) :
    excess (exchangeVec u i j) w + 1 = excess u w := by
  have h1 : (1 : Nat) = finSum n (fun k => if k = i then 1 else 0) := by
    rw [finSum_single]
  rw [h1]
  unfold excess
  rw [← finSum_add]
  apply finSum_congr
  intro k
  unfold exchangeVec
  by_cases hki : k = i
  · subst hki
    simp only [↓reduceIte]
    split <;> omega
  · by_cases hkj : k = j
    · subst hkj
      simp only [hki, ↓reduceIte, Nat.add_zero]
      split <;> split <;> omega
    · simp [hki, hkj]

theorem excess_eq_zero_iff {n : Nat} (u w : ExpVec n) :
    excess u w = 0 ↔ vecLe u w := by
  unfold excess vecLe
  rw [finSum_eq_zero_iff]
  constructor
  · intro h i
    have hi := h i
    split at hi <;> omega
  · intro h i
    have hi := h i
    split <;> omega

/-! ## Section 2: Finite Enumeration (Constructive, Zero Classical.choice) -/

def allFin : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => (allFin n).map Fin.castSucc ++ [Fin.last n]

theorem mem_allFin {n : Nat} (i : Fin n) : i ∈ allFin n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    simp only [allFin, List.mem_append, List.mem_map, List.mem_singleton]
    refine Fin.lastCases ?_ ?_ i
    · exact Or.inr rfl
    · intro j
      exact Or.inl ⟨j, ih j, rfl⟩

def extendSubset {n : Nat} (b : Bool) (S : Subset n) : Subset (n + 1) :=
  fun i => if h : i.val < n then S ⟨i.val, h⟩ else b

def allSubsets : (n : Nat) → List (Subset n)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => (allSubsets n).map (extendSubset false) ++ (allSubsets n).map (extendSubset true)

theorem mem_allSubsets {n : Nat} (S : Subset n) : S ∈ allSubsets n := by
  induction n with
  | zero =>
    simp only [allSubsets, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ m ih =>
    simp only [allSubsets, List.mem_append, List.mem_map]
    let S' : Subset m := fun j => S ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    have hS' : S' ∈ allSubsets m := ih S'
    have heq : extendSubset (S (Fin.last m)) S' = S := by
      funext i
      unfold extendSubset
      by_cases hlt : i.val < m
      · simp only [hlt, ↓reduceDIte]; rfl
      · simp only [hlt, ↓reduceDIte]
        have hlast : i = Fin.last m := by
          apply Fin.ext; simp only [Fin.val_last]; have := i.isLt; omega
        rw [hlast]
    cases hlast : S (Fin.last m)
    · rw [hlast] at heq
      exact Or.inl ⟨S', hS', heq⟩
    · rw [hlast] at heq
      exact Or.inr ⟨S', hS', heq⟩

def expEq {n : Nat} (u v : ExpVec n) : Bool :=
  (allFin n).all (fun i => decide (u i = v i))

theorem expEq_iff {n : Nat} (u v : ExpVec n) : expEq u v = true ↔ u = v := by
  unfold expEq
  rw [List.all_eq_true]
  constructor
  · intro h
    funext i
    have hi := h i (mem_allFin i)
    exact of_decide_eq_true hi
  · intro h i _
    subst h
    exact decide_eq_true rfl

def decExpEq {n : Nat} (u v : ExpVec n) : Decidable (u = v) :=
  if h : expEq u v = true then isTrue ((expEq_iff u v).mp h)
  else isFalse (fun heq => h ((expEq_iff u v).mpr heq))

instance {n : Nat} : DecidableEq (ExpVec n) := decExpEq

/-! ### Constructive argmax and argmin over nonempty lists -/

def listArgMax {α : Type} (score : α → Nat) : (l : List α) → l ≠ [] → α
  | [x], _ => x
  | x :: y :: rest, _ =>
    let best := listArgMax score (y :: rest) (List.cons_ne_nil _ _)
    if score best ≤ score x then x else best

theorem listArgMax_mem {α : Type} (score : α → Nat) (l : List α) (h : l ≠ []) :
    listArgMax score l h ∈ l := by
  match l with
  | [] => exact absurd rfl h
  | [x] => simp [listArgMax]
  | x :: y :: rest =>
    simp only [listArgMax]
    split
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (listArgMax_mem score (y :: rest) (List.cons_ne_nil _ _))

theorem listArgMax_ge {α : Type} (score : α → Nat) (l : List α) (h : l ≠ []) :
    ∀ x ∈ l, score x ≤ score (listArgMax score l h) := by
  match l with
  | [] => exact absurd rfl h
  | [x] =>
    intro z hz
    simp only [List.mem_singleton] at hz
    subst hz
    exact Nat.le_refl _
  | x :: y :: rest =>
    intro z hz
    have ih := listArgMax_ge score (y :: rest) (List.cons_ne_nil _ _)
    simp only [listArgMax]
    split
    · rename_i hge
      cases List.mem_cons.mp hz with
      | inl hzx => subst hzx; exact Nat.le_refl _
      | inr hzr => exact Nat.le_trans (ih z hzr) hge
    · rename_i hlt
      cases List.mem_cons.mp hz with
      | inl hzx => subst hzx; omega
      | inr hzr => exact ih z hzr

def listArgMin {α : Type} (score : α → Nat) : (l : List α) → l ≠ [] → α
  | [x], _ => x
  | x :: y :: rest, _ =>
    let best := listArgMin score (y :: rest) (List.cons_ne_nil _ _)
    if score x ≤ score best then x else best

theorem listArgMin_mem {α : Type} (score : α → Nat) (l : List α) (h : l ≠ []) :
    listArgMin score l h ∈ l := by
  match l with
  | [] => exact absurd rfl h
  | [x] => simp [listArgMin]
  | x :: y :: rest =>
    simp only [listArgMin]
    split
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (listArgMin_mem score (y :: rest) (List.cons_ne_nil _ _))

theorem listArgMin_le {α : Type} (score : α → Nat) (l : List α) (h : l ≠ []) :
    ∀ x ∈ l, score (listArgMin score l h) ≤ score x := by
  match l with
  | [] => exact absurd rfl h
  | [x] =>
    intro z hz
    simp only [List.mem_singleton] at hz
    subst hz
    exact Nat.le_refl _
  | x :: y :: rest =>
    intro z hz
    have ih := listArgMin_le score (y :: rest) (List.cons_ne_nil _ _)
    simp only [listArgMin]
    split
    · rename_i hle
      cases List.mem_cons.mp hz with
      | inl hzx => subst hzx; exact Nat.le_refl _
      | inr hzr => exact Nat.le_trans hle (ih z hzr)
    · rename_i hgt
      cases List.mem_cons.mp hz with
      | inl hzx => subst hzx; omega
      | inr hzr => exact ih z hzr

/-! ## Section 3: Discrete Polymatroids, Exchange Transitivity, and Edmonds Duality -/

def HasExchange {n : Nat} (B : ExpVec n → Prop) : Prop :=
  ∀ u v, B u → B v → ∀ i : Fin n, v i < u i →
    ∃ j : Fin n, u j < v j ∧ B (exchangeVec u i j)

def IsSubmodular {n : Nat} (ρ : Subset n → Nat) : Prop :=
  ∀ A B : Subset n, ρ (sunion A B) + ρ (sinter A B) ≤ ρ A + ρ B

def IsSupermodular {n : Nat} (τ : Subset n → Nat) : Prop :=
  ∀ A B : Subset n, τ A + τ B ≤ τ (sunion A B) + τ (sinter A B)

def IsMonotone {n : Nat} (f : Subset n → Nat) : Prop :=
  ∀ A B : Subset n, ssub A B → f A ≤ f B

def BaseSet {n : Nat} (ρ : Subset n → Nat) (u : ExpVec n) : Prop :=
  vecDeg u = ρ sfull ∧ ∀ S : Subset n, subsetSum u S ≤ ρ S

/-- T03: Universal 2-line transitivity of the polymatroid exchange graph. -/
theorem exchange_step_trans {n : Nat} {B : ExpVec n → Prop} (hB : HasExchange B)
    {u : ExpVec n} {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hua : 0 < u a) (hub : 0 < u b)
    (h1 : B (exchangeVec u a b)) (h2 : B (exchangeVec u b c)) :
    B (exchangeVec u a c) := by
  have hxa : exchangeVec u a b a < exchangeVec u b c a := by
    simp [exchangeVec, hab, hac]
    omega
  obtain ⟨j, hj, hmem⟩ := hB (exchangeVec u b c) (exchangeVec u a b) h2 h1 a hxa
  have hjb : j = b := by
    by_cases h1j : j = b
    · exact h1j
    · exfalso
      by_cases h2j : j = a
      · subst h2j
        simp [exchangeVec, hab, hac] at hj
        omega
      · by_cases h3j : j = c
        · subst h3j
          simp [exchangeVec, hbc.symm, hac.symm] at hj
          omega
        · simp [exchangeVec, h1j, h2j, h3j] at hj
  have heq : exchangeVec (exchangeVec u b c) a j = exchangeVec u a c := by
    rw [hjb]
    funext k
    unfold exchangeVec
    by_cases hka : k = a
    · subst hka; simp [hab, hac]
    · by_cases hkb : k = b
      · subst hkb; simp [hka, hbc]; omega
      · by_cases hkc : k = c
        · subst hkc; simp [hka, hkb]
        · simp [hka, hkb, hkc]
  rw [← heq]
  exact hmem

/-- T04a & T04b: Tight-set lattice closure under union and intersection. -/
theorem submodular_tight_union {n : Nat} {ρ : Subset n → Nat} (hsub : IsSubmodular ρ)
    {u : ExpVec n} (hu : BaseSet ρ u) {A B : Subset n}
    (hA : subsetSum u A = ρ A) (hB : subsetSum u B = ρ B) :
    subsetSum u (sunion A B) = ρ (sunion A B) := by
  have hmod := subsetSum_modular u A B
  have hsm := hsub A B
  have h1 := hu.2 (sunion A B)
  have h2 := hu.2 (sinter A B)
  omega

theorem submodular_tight_inter {n : Nat} {ρ : Subset n → Nat} (hsub : IsSubmodular ρ)
    {u : ExpVec n} (hu : BaseSet ρ u) {A B : Subset n}
    (hA : subsetSum u A = ρ A) (hB : subsetSum u B = ρ B) :
    subsetSum u (sinter A B) = ρ (sinter A B) := by
  have hmod := subsetSum_modular u A B
  have hsm := hsub A B
  have h1 := hu.2 (sunion A B)
  have h2 := hu.2 (sinter A B)
  omega

/-- Constructive union of all tight subsets for u not containing i. -/
def unionTightAvoid {n : Nat} (ρ : Subset n → Nat) (u : ExpVec n) (i : Fin n) : Subset n :=
  (allSubsets n).foldl
    (fun acc S => if decide (subsetSum u S = ρ S) && !(S i) then sunion acc S else acc)
    sempty

theorem unionTightAvoid_props {n : Nat} {ρ : Subset n → Nat} (hsub : IsSubmodular ρ)
    (h0 : ρ sempty = 0) {u : ExpVec n} (hu : BaseSet ρ u) (i : Fin n) :
    subsetSum u (unionTightAvoid ρ u i) = ρ (unionTightAvoid ρ u i) ∧
    unionTightAvoid ρ u i i = false ∧
    (∀ S : Subset n, subsetSum u S = ρ S → S i = false → ssub S (unionTightAvoid ρ u i)) := by
  suffices hgen : ∀ (L : List (Subset n)) (init : Subset n),
      subsetSum u init = ρ init → init i = false →
      let res := L.foldl (fun acc S => if decide (subsetSum u S = ρ S) && !(S i) then sunion acc S else acc) init
      subsetSum u res = ρ res ∧ res i = false ∧ ssub init res ∧
      (∀ S ∈ L, subsetSum u S = ρ S → S i = false → ssub S res) by
    have hinit1 : subsetSum u sempty = ρ sempty := by rw [subsetSum_empty, h0]
    have hinit2 : sempty i = false := rfl
    have ⟨h1, h2, _, h4⟩ := hgen (allSubsets n) sempty hinit1 hinit2
    exact ⟨h1, h2, fun S hSt hSi => h4 S (mem_allSubsets S) hSt hSi⟩
  intro L
  induction L with
  | nil =>
    intro init h1 h2
    refine ⟨h1, h2, fun k hk => hk, fun S hS => nomatch hS⟩
  | cons T rest ih =>
    intro init h1 h2
    simp only [List.foldl_cons]
    cases hcond : (decide (subsetSum u T = ρ T) && !(T i))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ⟨r1, r2, r3, r4⟩ := ih init h1 h2
      refine ⟨r1, r2, r3, ?_⟩
      intro S hS hSt hSi
      cases List.mem_cons.mp hS with
      | inl hST =>
        subst hST
        simp [hSt, hSi] at hcond
      | inr hSr =>
        exact r4 S hSr hSt hSi
    · simp only [↓reduceIte]
      have hT1 : subsetSum u T = ρ T := by
        have := (Bool.and_eq_true _ _).mp hcond
        exact of_decide_eq_true this.1
      have hT2 : T i = false := by
        have := (Bool.and_eq_true _ _).mp hcond
        cases hTi : T i
        · rfl
        · rw [hTi] at this; simp at this
      have hunion1 : subsetSum u (sunion init T) = ρ (sunion init T) :=
        submodular_tight_union hsub hu h1 hT1
      have hunion2 : sunion init T i = false := by
        simp [sunion, h2, hT2]
      have ⟨r1, r2, r3, r4⟩ := ih (sunion init T) hunion1 hunion2
      refine ⟨r1, r2, ?_, ?_⟩
      · intro k hk
        exact r3 k (by simp [sunion, hk])
      · intro S hS hSt hSi
        cases List.mem_cons.mp hS with
        | inl hST =>
          subst hST
          intro k hk
          exact r3 k (by simp [sunion, hk])
        | inr hSr =>
          exact r4 S hSr hSt hSi

/-- T05: Universal all-n Edmonds Base-Exchange Theorem:
    for ANY submodular ρ with ρ(∅) = 0, BaseSet ρ satisfies the polymatroid exchange axiom. -/
theorem submodular_implies_exchange {n : Nat} {ρ : Subset n → Nat}
    (hsub : IsSubmodular ρ) (h0 : ρ sempty = 0) :
    HasExchange (BaseSet ρ) := by
  intro u v hu hv i hi
  have ⟨hUtight, hUi, hUmax⟩ := unionTightAvoid_props hsub h0 hu i
  have hvU : subsetSum v (unionTightAvoid ρ u i) ≤ subsetSum u (unionTightAvoid ρ u i) := by
    rw [hUtight]
    exact hv.2 (unionTightAvoid ρ u i)
  have hUc_le : subsetSum u (scompl (unionTightAvoid ρ u i)) ≤ subsetSum v (scompl (unionTightAvoid ρ u i)) := by
    have h1 := subsetSum_compl u (unionTightAvoid ρ u i)
    have h2 := subsetSum_compl v (unionTightAvoid ρ u i)
    rw [hu.1] at h1
    rw [hv.1] at h2
    omega
  have hcomp_i : scompl (unionTightAvoid ρ u i) i = true := by simp [scompl, hUi]
  have hex : ∃ j : Fin n,
      (if scompl (unionTightAvoid ρ u i) j && decide (j ≠ i) then u j else 0) <
      (if scompl (unionTightAvoid ρ u i) j && decide (j ≠ i) then v j else 0) := by
    apply exists_lt_of_finSum_lt
    have hsum_u : subsetSum u (scompl (unionTightAvoid ρ u i)) =
        finSum n (fun k => if scompl (unionTightAvoid ρ u i) k && decide (k ≠ i) then u k else 0) + u i := by
      have hsingle := finSum_single i (u i)
      rw [← hsingle, ← finSum_add]
      unfold subsetSum
      apply finSum_congr
      intro k
      by_cases hki : k = i
      · subst hki; simp [hcomp_i]
      · simp [hki]
    have hsum_v : subsetSum v (scompl (unionTightAvoid ρ u i)) =
        finSum n (fun k => if scompl (unionTightAvoid ρ u i) k && decide (k ≠ i) then v k else 0) + v i := by
      have hsingle := finSum_single i (v i)
      rw [← hsingle, ← finSum_add]
      unfold subsetSum
      apply finSum_congr
      intro k
      by_cases hki : k = i
      · subst hki; simp [hcomp_i]
      · simp [hki]
    omega
  obtain ⟨j, hj⟩ := hex
  have hjU : unionTightAvoid ρ u i j = false := by
    cases hUj : unionTightAvoid ρ u i j
    · rfl
    · simp [scompl, hUj] at hj
  have hji : j ≠ i := by
    intro heq
    subst heq
    simp at hj
  have huj_lt : u j < v j := by
    have hcomp_j : scompl (unionTightAvoid ρ u i) j = true := by simp [scompl, hjU]
    simp [hcomp_j, hji] at hj
    exact hj
  refine ⟨j, huj_lt, ?_, ?_⟩
  · rw [vecDeg_exchangeVec u hji.symm (by omega)]
    exact hu.1
  · intro S
    have hstep := subsetSum_exchangeVec u hji.symm (by omega) S
    cases hSi : S i <;> cases hSj : S j
    · simp [hSi, hSj] at hstep; have := hu.2 S; omega
    · simp [hSi, hSj] at hstep
      have hnot_tight : subsetSum u S ≠ ρ S := by
        intro htight
        have hsubU := hUmax S htight hSi
        have := hsubU j hSj
        rw [hjU] at this
        cases this
      have hle := hu.2 S
      omega
    · simp [hSi, hSj] at hstep; have := hu.2 S; omega
    · simp [hSi, hSj] at hstep; have := hu.2 S; omega

/-! ## Section 4: Finite Polymatroid Lists — Submodularity of ρ_B and Upper-Set Theorem -/

def IsPolymatroidList {n : Nat} (d : Nat) (G : List (ExpVec n)) : Prop :=
  G ≠ [] ∧ (∀ u ∈ G, vecDeg u = d) ∧ HasExchange (fun u => u ∈ G)

def rhoOf {n : Nat} (G : List (ExpVec n)) (hG : G ≠ []) (S : Subset n) : Nat :=
  subsetSum (listArgMax (fun u => subsetSum u S) G hG) S

def tauOf {n : Nat} (G : List (ExpVec n)) (hG : G ≠ []) (S : Subset n) : Nat :=
  subsetSum (listArgMin (fun u => subsetSum u S) G hG) S

theorem rhoOf_ge {n : Nat} {G : List (ExpVec n)} (hG : G ≠ []) (S : Subset n) :
    ∀ u ∈ G, subsetSum u S ≤ rhoOf G hG S :=
  listArgMax_ge (fun u => subsetSum u S) G hG

theorem rhoOf_attained {n : Nat} {G : List (ExpVec n)} (hG : G ≠ []) (S : Subset n) :
    ∃ u ∈ G, subsetSum u S = rhoOf G hG S :=
  ⟨listArgMax (fun u => subsetSum u S) G hG, listArgMax_mem _ G hG, rfl⟩

theorem tauOf_le {n : Nat} {G : List (ExpVec n)} (hG : G ≠ []) (S : Subset n) :
    ∀ u ∈ G, tauOf G hG S ≤ subsetSum u S :=
  listArgMin_le (fun u => subsetSum u S) G hG

theorem tauOf_attained {n : Nat} {G : List (ExpVec n)} (hG : G ≠ []) (S : Subset n) :
    ∃ u ∈ G, subsetSum u S = tauOf G hG S :=
  ⟨listArgMin (fun u => subsetSum u S) G hG, listArgMin_mem _ G hG, rfl⟩

theorem rho_tau_compl {n d : Nat} {G : List (ExpVec n)} (hG : G ≠ [])
    (hdeg : ∀ u ∈ G, vecDeg u = d) (S : Subset n) :
    rhoOf G hG S + tauOf G hG (scompl S) = d := by
  obtain ⟨u, hu, hu_eq⟩ := rhoOf_attained hG S
  obtain ⟨v, hv, hv_eq⟩ := tauOf_attained hG (scompl S)
  have h1 : subsetSum u S + subsetSum u (scompl S) = d := by
    rw [subsetSum_compl, hdeg u hu]
  have h2 : subsetSum v S + subsetSum v (scompl S) = d := by
    rw [subsetSum_compl, hdeg v hv]
  have h3 := tauOf_le hG (scompl S) u hu
  have h4 := rhoOf_ge hG S v hv
  omega

theorem rhoOf_empty {n : Nat} {G : List (ExpVec n)} (hG : G ≠ []) :
    rhoOf G hG sempty = 0 := by
  unfold rhoOf; exact subsetSum_empty _

theorem rhoOf_full {n d : Nat} {G : List (ExpVec n)} (hG : G ≠ [])
    (hdeg : ∀ u ∈ G, vecDeg u = d) :
    rhoOf G hG sfull = d := by
  unfold rhoOf
  rw [subsetSum_full]
  exact hdeg _ (listArgMax_mem _ G hG)

theorem rhoOf_monotone {n : Nat} {G : List (ExpVec n)} (hG : G ≠ []) :
    IsMonotone (rhoOf G hG) := by
  intro A B hAB
  obtain ⟨u, hu, hu_eq⟩ := rhoOf_attained hG A
  calc rhoOf G hG A = subsetSum u A := hu_eq.symm
    _ ≤ subsetSum u B := subsetSum_mono_set u hAB
    _ ≤ rhoOf G hG B := rhoOf_ge hG B u hu

/-- Helper: lexicographic linear scoring separates first component. -/
theorem lex_score_ge {d a1 b1 a2 b2 : Nat}
    (hb1 : b1 ≤ d) (hge : (d + 1) * a2 + b2 ≤ (d + 1) * a1 + b1) :
    a2 ≤ a1 := by
  by_cases h : a2 ≤ a1
  · exact h
  · exfalso
    have h1 : a1 + 1 ≤ a2 := by omega
    have h2 : (d + 1) * (a1 + 1) ≤ (d + 1) * a2 := Nat.mul_le_mul_left (d + 1) h1
    rw [Nat.mul_add, Nat.mul_one] at h2
    omega

/-- Simultaneous maximizer for (X ∩ Y, X ∪ Y) in any polymatroid list. -/
theorem exists_simultaneous_max {n d : Nat} {G : List (ExpVec n)}
    (hP : IsPolymatroidList d G) (X Y : Subset n) :
    ∃ u ∈ G, subsetSum u (sinter X Y) = rhoOf G hP.1 (sinter X Y) ∧
             subsetSum u (sunion X Y) = rhoOf G hP.1 (sunion X Y) := by
  let A := sinter X Y
  let C := sunion X Y
  have hAC : ssub A C := by
    intro k hk
    simp only [A, C, sinter, sunion, Bool.and_eq_true, Bool.or_eq_true] at hk ⊢
    exact Or.inl hk.1
  let score : ExpVec n → Nat := fun u => (d + 1) * subsetSum u A + subsetSum u C
  let u0 := listArgMax score G hP.1
  have hu0_mem : u0 ∈ G := listArgMax_mem score G hP.1
  have hu0_A : subsetSum u0 A = rhoOf G hP.1 A := by
    obtain ⟨w, hw, hwA⟩ := rhoOf_attained hP.1 A
    have hge : score w ≤ score u0 := listArgMax_ge score G hP.1 w hw
    have hle : subsetSum u0 A ≤ rhoOf G hP.1 A := rhoOf_ge hP.1 A u0 hu0_mem
    have hC1 : subsetSum u0 C ≤ d := by
      have := subsetSum_compl u0 C; have := hP.2.1 u0 hu0_mem; omega
    have hgeA : subsetSum w A ≤ subsetSum u0 A := lex_score_ge hC1 hge
    omega
  suffices hstep : ∀ k : Nat, ∀ u v, u ∈ G → v ∈ G →
      (∀ w ∈ G, score w ≤ score u) →
      subsetSum v C = rhoOf G hP.1 C →
      l1Dist u v ≤ k →
      subsetSum u C = rhoOf G hP.1 C by
    obtain ⟨v0, hv0, hv0C⟩ := rhoOf_attained hP.1 C
    exact ⟨u0, hu0_mem, hu0_A, hstep (l1Dist u0 v0) u0 v0 hu0_mem hv0 (listArgMax_ge score G hP.1) hv0C (Nat.le_refl _)⟩
  intro k
  induction k with
  | zero =>
    intro u v hu hv _ hvC hdist
    have hzero : l1Dist u v = 0 := by omega
    have heq : u = v := by
      funext i
      have hi := (finSum_eq_zero_iff.mp hzero) i
      split at hi <;> omega
    subst heq; exact hvC
  | succ m ih =>
    intro u v hu hv hmax hvC hdist
    have hleC : subsetSum u C ≤ rhoOf G hP.1 C := rhoOf_ge hP.1 C u hu
    by_cases heqC : subsetSum u C = rhoOf G hP.1 C
    · exact heqC
    · exfalso
      have hltC : subsetSum u C < subsetSum v C := by omega
      have hcompl_lt : subsetSum v (scompl C) < subsetSum u (scompl C) := by
        have h1 := subsetSum_compl u C; have h2 := subsetSum_compl v C
        rw [hP.2.1 u hu] at h1; rw [hP.2.1 v hv] at h2; omega
      obtain ⟨i, hi⟩ := exists_lt_of_finSum_lt hcompl_lt
      have hiC : C i = false := by
        cases hCi : C i
        · rfl
        · simp [scompl, hCi] at hi
      have hvi_lt : v i < u i := by
        have hci : scompl C i = true := by simp [scompl, hiC]
        simp [hci] at hi; exact hi
      have hiA : A i = false := by
        cases hAi : A i
        · rfl
        · have := hAC i hAi; rw [hiC] at this; cases this
      obtain ⟨j, hj, hu'_mem⟩ := hP.2.2 u v hu hv i hvi_lt
      have hne : i ≠ j := by intro heq; subst heq; omega
      have hA_step := subsetSum_exchangeVec u hne (by omega) A
      have hC_step := subsetSum_exchangeVec u hne (by omega) C
      simp [hiA] at hA_step
      simp [hiC] at hC_step
      have hsc_le : score (exchangeVec u i j) ≤ score u := hmax (exchangeVec u i j) hu'_mem
      cases hCj : C j
      · have hjA : A j = false := by
          cases hAj : A j
          · rfl
          · have := hAC j hAj; rw [hCj] at this; cases this
        simp [hjA] at hA_step
        simp [hCj] at hC_step
        have hsc_eq : score (exchangeVec u i j) = score u := by
          dsimp only [score]; rw [hA_step, hC_step]
        have hdist_step := l1Dist_exchangeVec_step u v hvi_lt hj
        have hmax' : ∀ w ∈ G, score w ≤ score (exchangeVec u i j) :=
          fun w hw => by rw [hsc_eq]; exact hmax w hw
        have hres := ih (exchangeVec u i j) v hu'_mem hv hmax' hvC (by omega)
        rw [hC_step] at hres
        exact heqC hres
      · simp [hCj] at hC_step
        have hAge : subsetSum u A ≤ subsetSum (exchangeVec u i j) A := by
          cases hAj : A j <;> simp [hAj] at hA_step <;> omega
        have hmul : (d + 1) * subsetSum u A ≤ (d + 1) * subsetSum (exchangeVec u i j) A :=
          Nat.mul_le_mul_left (d + 1) hAge
        dsimp only [score] at hsc_le
        omega

/-- T06: Universal all-n submodularity of ρ_B and supermodularity of τ_B for any polymatroid list. -/
theorem exchange_implies_submodular {n d : Nat} {G : List (ExpVec n)}
    (hP : IsPolymatroidList d G) :
    IsSubmodular (rhoOf G hP.1) := by
  intro X Y
  obtain ⟨u, hu, h1, h2⟩ := exists_simultaneous_max hP X Y
  have hmod := subsetSum_modular u X Y
  have hX := rhoOf_ge hP.1 X u hu
  have hY := rhoOf_ge hP.1 Y u hu
  omega

theorem exchange_implies_supermodular {n d : Nat} {G : List (ExpVec n)}
    (hP : IsPolymatroidList d G) :
    IsSupermodular (tauOf G hP.1) := by
  intro A B
  have hsub := exchange_implies_submodular hP (scompl A) (scompl B)
  have h1 := rho_tau_compl hP.1 hP.2.1 (scompl A)
  have h2 := rho_tau_compl hP.1 hP.2.1 (scompl B)
  have h3 := rho_tau_compl hP.1 hP.2.1 (sunion (scompl A) (scompl B))
  have h4 := rho_tau_compl hP.1 hP.2.1 (sinter (scompl A) (scompl B))
  have hcA : scompl (scompl A) = A := by funext i; simp [scompl]
  have hcB : scompl (scompl B) = B := by funext i; simp [scompl]
  have hdm1 : scompl (sunion (scompl A) (scompl B)) = sinter A B := by
    funext i; simp only [scompl, sunion, sinter]; cases A i <;> cases B i <;> rfl
  have hdm2 : scompl (sinter (scompl A) (scompl B)) = sunion A B := by
    funext i; simp only [scompl, sunion, sinter]; cases A i <;> cases B i <;> rfl
  rw [hcA] at h1; rw [hcB] at h2; rw [hdm1] at h3; rw [hdm2] at h4
  omega

/-- T07: Universal all-n Upper-Set / Prime-Power Intersection Characterization of Polymatroidal Ideals. -/
theorem exchange_implies_upper_set {n d : Nat} {G : List (ExpVec n)}
    (hP : IsPolymatroidList d G) (w : ExpVec n) :
    (∃ u ∈ G, vecLe u w) ↔ (∀ A : Subset n, tauOf G hP.1 A ≤ subsetSum w A) := by
  constructor
  · rintro ⟨u, hu, hle⟩ A
    exact Nat.le_trans (tauOf_le hP.1 A u hu) (subsetSum_mono_vec hle A)
  · intro htau
    let u := listArgMin (fun x => excess x w) G hP.1
    have hu : u ∈ G := listArgMin_mem (fun x => excess x w) G hP.1
    have humin : ∀ x ∈ G, excess u w ≤ excess x w := listArgMin_le (fun x => excess x w) G hP.1
    by_cases he0 : excess u w = 0
    · exact ⟨u, hu, (excess_eq_zero_iff u w).mp he0⟩
    · exfalso
      let inT : Subset n := fun k =>
        decide (u k < w k) ||
        (allFin n).any (fun j => decide (u j < w j) && decide (k ≠ j) && decide (0 < u k) && decide (exchangeVec u k j ∈ G))
      have hP_disj : ∀ i : Fin n, w i < u i → inT i = false := by
        intro i hi
        cases hTi : inT i
        · rfl
        · exfalso
          simp only [inT, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hTi
          cases hTi with
          | inl hlt => omega
          | inr hex =>
            obtain ⟨j, _, hcond⟩ := hex
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            have ⟨⟨⟨hjlt, _⟩, _⟩, hmem⟩ := hcond
            have hdec := excess_exchangeVec_decrease u w hi hjlt
            have hle := humin (exchangeVec u i j) hmem
            omega
      have hQ_sub : ∀ j : Fin n, u j < w j → inT j = true := by
        intro j hj
        simp only [inT, Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inl hj
      have hno_edge : ∀ a b : Fin n, inT a = false → inT b = true → 0 < u a →
          exchangeVec u a b ∉ G := by
        intro a b ha hb hua hmem
        have hab : a ≠ b := by intro heq; subst heq; rw [ha] at hb; cases hb
        simp only [inT, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hb
        cases hb with
        | inl hblt =>
          have hTa : inT a = true := by
            simp only [inT, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
            refine Or.inr ⟨b, mem_allFin b, ?_⟩
            simp [hblt, hab, hua, hmem]
          rw [ha] at hTa; cases hTa
        | inr hex =>
          obtain ⟨c, _, hcond⟩ := hex
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have ⟨⟨⟨hclt, hbc⟩, hub⟩, hmem_bc⟩ := hcond
          have hac : a ≠ c := by
            intro heq; subst heq
            have := hQ_sub a hclt
            rw [ha] at this; cases this
          have hmem_ac := exchange_step_trans hP.2.2 hab hbc hac hua hub hmem hmem_bc
          have hTa : inT a = true := by
            simp only [inT, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
            refine Or.inr ⟨c, mem_allFin c, ?_⟩
            simp [hclt, hac, hua, hmem_ac]
          rw [ha] at hTa; cases hTa
      have htight : subsetSum u inT = rhoOf G hP.1 inT := by
        suffices hle_all : ∀ k : Nat, ∀ v ∈ G, l1Dist u v ≤ k → subsetSum v inT ≤ subsetSum u inT by
          obtain ⟨v0, hv0, hv0_eq⟩ := rhoOf_attained hP.1 inT
          have h1 := hle_all (l1Dist u v0) v0 hv0 (Nat.le_refl _)
          have h2 := rhoOf_ge hP.1 inT u hu
          omega
        intro k
        induction k with
        | zero =>
          intro v _ hdist
          have hzero : l1Dist u v = 0 := by omega
          have heq : u = v := by
            funext i; have hi := (finSum_eq_zero_iff.mp hzero) i; split at hi <;> omega
          subst heq; exact Nat.le_refl _
        | succ m ih =>
          intro v hv hdist
          by_cases hle : subsetSum v inT ≤ subsetSum u inT
          · exact hle
          · exfalso
            have hlt : subsetSum u inT < subsetSum v inT := by omega
            cases hex_c : (allFin n).any (fun c => !(inT c) && decide (u c < v c))
            · have hvc_le : ∀ c : Fin n, inT c = false → v c ≤ u c := by
                intro c hc
                by_cases hgt : u c < v c
                · exfalso
                  have htrue : (allFin n).any (fun c => !(inT c) && decide (u c < v c)) = true := by
                    rw [List.any_eq_true]
                    exact ⟨c, mem_allFin c, by simp [hc, hgt]⟩
                  rw [hex_c] at htrue; cases htrue
                · omega
              have hcomp_lt : subsetSum v (scompl inT) < subsetSum u (scompl inT) := by
                have h1 := subsetSum_compl u inT; have h2 := subsetSum_compl v inT
                rw [hP.2.1 u hu] at h1; rw [hP.2.1 v hv] at h2; omega
              obtain ⟨a, ha⟩ := exists_lt_of_finSum_lt hcomp_lt
              have haT : inT a = false := by
                cases hTa : inT a
                · rfl
                · simp [scompl, hTa] at ha
              have hva_lt : v a < u a := by
                have hca : scompl inT a = true := by simp [scompl, haT]
                simp [hca] at ha; exact ha
              obtain ⟨b, hb_lt, hu'_mem⟩ := hP.2.2 u v hu hv a hva_lt
              have hbT : inT b = true := by
                cases hTb : inT b
                · have := hvc_le b hTb; omega
                · rfl
              exact hno_edge a b haT hbT (by omega) hu'_mem
            · rw [List.any_eq_true] at hex_c
              obtain ⟨c, _, hc_cond⟩ := hex_c
              simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc_cond
              obtain ⟨hcT, huc_lt⟩ := hc_cond
              obtain ⟨b, hb_lt, hv'_mem⟩ := hP.2.2 v u hv hu c huc_lt
              have hne : c ≠ b := by intro heq; subst heq; omega
              have hstep := subsetSum_exchangeVec v hne (by omega) inT
              simp [hcT] at hstep
              have hv'_ge : subsetSum v inT ≤ subsetSum (exchangeVec v c b) inT := by
                cases hTb : inT b <;> simp [hTb] at hstep <;> omega
              have hdist_step := l1Dist_exchangeVec_step v u huc_lt hb_lt
              have hsym : ∀ x y : ExpVec n, l1Dist x y = l1Dist y x := by
                intro x y; unfold l1Dist; apply finSum_congr; intro r; split <;> split <;> omega
              rw [hsym] at hdist_step
              rw [hsym v u] at hdist_step
              have hcontra := ih (exchangeVec v c b) hv'_mem (by omega)
              omega
      let A := scompl inT
      have hsurp : ∃ i : Fin n, w i < u i := by
        have hpos : 0 < excess u w := by omega
        have h0 : finSum n (fun _ => 0) < excess u w := by rw [finSum_zero]; exact hpos
        obtain ⟨i, hi⟩ := exists_lt_of_finSum_lt h0
        split at hi
        · rename_i hlt; exact ⟨i, hlt⟩
        · omega
      obtain ⟨i0, hi0⟩ := hsurp
      have hwA_lt : subsetSum w A < subsetSum u A := by
        apply finSum_lt_of_le_exists_lt
        · intro k
          cases hAk : A k
          · exact Nat.le_refl 0
          · have hTk : inT k = false := by
              cases h : inT k
              · rfl
              · simp [A, scompl, h] at hAk
            by_cases hlt : u k < w k
            · have := hQ_sub k hlt; rw [hTk] at this; cases this
            · simp; omega
        · refine ⟨i0, ?_⟩
          have hAi0 : A i0 = true := by simp [A, scompl, hP_disj i0 hi0]
          simp [hAi0, hi0]
      have hcompl_u := subsetSum_compl u inT
      have hrt := rho_tau_compl hP.1 hP.2.1 inT
      have hdeg_u := hP.2.1 u hu
      have htauA : tauOf G hP.1 (scompl inT) ≤ subsetSum w A := htau A
      have hcompl_u' : subsetSum u inT + subsetSum u A = vecDeg u := hcompl_u
      omega

/-! ## Section 5: Localization, Supermodular Gluing, and Bandari-Herzog Theorem -/

/-- Pure-Init skip-index map Fin n → Fin (n+1) skipping k. -/
def skipIdx {n : Nat} (k : Fin (n + 1)) (j : Fin n) : Fin (n + 1) :=
  if h : j.val < k.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩

theorem skipIdx_ne {n : Nat} (k : Fin (n + 1)) (j : Fin n) : skipIdx k j ≠ k := by
  intro h
  have hv := congrArg Fin.val h
  unfold skipIdx at hv
  split at hv <;> simp at hv <;> omega

theorem skipIdx_inj {n : Nat} {k : Fin (n + 1)} {j1 j2 : Fin n}
    (h : skipIdx k j1 = skipIdx k j2) : j1 = j2 := by
  have hv := congrArg Fin.val h
  unfold skipIdx at hv
  split at hv <;> split at hv <;> simp at hv <;> apply Fin.ext <;> omega

theorem exists_skipIdx_eq {n : Nat} (k i : Fin (n + 1)) (hne : i ≠ k) :
    ∃ j : Fin n, skipIdx k j = i := by
  have hval_ne : i.val ≠ k.val := fun h => hne (Fin.ext h)
  by_cases hlt : i.val < k.val
  · refine ⟨⟨i.val, by omega⟩, ?_⟩
    apply Fin.ext
    unfold skipIdx
    simp [hlt]
  · refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
    apply Fin.ext
    unfold skipIdx
    have hnot : ¬ (i.val - 1 < k.val) := by omega
    simp [hnot]
    omega

/-- Drop coordinate k from an exponent vector in Nat^{n+1} to get Nat^n. -/
def dropCoord {n : Nat} (k : Fin (n + 1)) (u : ExpVec (n + 1)) : ExpVec n :=
  fun j => u (skipIdx k j)

/-- Drop coordinate k from a subset of Fin (n+1) to get a subset of Fin n. -/
def dropSubset {n : Nat} (k : Fin (n + 1)) (A : Subset (n + 1)) : Subset n :=
  fun j => A (skipIdx k j)

theorem finSum_succ {n : Nat} (f : Fin (n + 1) → Nat) :
    finSum (n + 1) f = finSum n (fun i => f i.castSucc) + f (Fin.last n) := rfl

theorem subsetSum_dropCoord {n : Nat} (k : Fin (n + 1)) (u : ExpVec (n + 1))
    (A : Subset (n + 1)) (hk : A k = false) :
    subsetSum (dropCoord k u) (dropSubset k A) = subsetSum u A := by
  induction n with
  | zero =>
    have hk0 : k = 0 := fin_eq_zero_of_one k
    subst hk0
    unfold subsetSum dropCoord dropSubset
    simp [finSum, hk]
  | succ m ih =>
    refine Fin.lastCases ?_ ?_ k hk
    · intro hlast
      unfold subsetSum dropCoord dropSubset
      rw [finSum_succ (n := m + 1)]
      simp only [hlast, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      apply finSum_congr
      intro j
      have hskip : skipIdx (Fin.last (m + 1)) j = j.castSucc := by
        apply Fin.ext
        unfold skipIdx
        simp [Fin.val_last]
      rw [hskip]
    · intro k' hk'
      unfold subsetSum dropCoord dropSubset
      rw [finSum_succ (n := m), finSum_succ (n := m + 1)]
      have hlast_eq : skipIdx k'.castSucc (Fin.last m) = Fin.last (m + 1) := by
        apply Fin.ext
        unfold skipIdx
        have hnot : ¬ (m < k'.val) := by omega
        simp [Fin.val_last, Fin.val_castSucc, hnot]
      have hcast_eq : ∀ j : Fin m, skipIdx k'.castSucc j.castSucc = (skipIdx k' j).castSucc := by
        intro j
        apply Fin.ext
        unfold skipIdx
        simp only [Fin.val_castSucc]
        split <;> simp
      have hrec := ih k' (fun j => u j.castSucc) (fun j => A j.castSucc) hk'
      unfold subsetSum dropCoord dropSubset at hrec
      rw [finSum_congr (g := fun j => if A (skipIdx k' j).castSucc then u (skipIdx k' j).castSucc else 0)]
      · rw [hrec, hlast_eq]
      · intro j; rw [hcast_eq j]

/-- Ideal membership predicate for a finite generator list G. -/
def InIdeal {n : Nat} (G : List (ExpVec n)) (w : ExpVec n) : Prop :=
  ∃ g ∈ G, vecLe g w

/-- A list Gk represents the single-variable localization I(p_{[n+1] \ {k}}). -/
def IsLocAt {n : Nat} (G : List (ExpVec (n + 1))) (k : Fin (n + 1)) (Gk : List (ExpVec n)) : Prop :=
  (∀ g ∈ Gk, ∃ u ∈ G, g = dropCoord k u) ∧
  (∀ u ∈ G, InIdeal Gk (dropCoord k u))

/-- T08: Universal localization invariance of τ: τ_{G_k}(A \ {k}) = τ_G(A) whenever k ∉ A. -/
theorem tau_localization_eq {n : Nat} {G : List (ExpVec (n + 1))} (hG : G ≠ [])
    {k : Fin (n + 1)} {Gk : List (ExpVec n)} (hGk : Gk ≠ [])
    (hloc : IsLocAt G k Gk) (A : Subset (n + 1)) (hk : A k = false) :
    tauOf Gk hGk (dropSubset k A) = tauOf G hG A := by
  have hle1 : tauOf G hG A ≤ tauOf Gk hGk (dropSubset k A) := by
    obtain ⟨g, hg, hg_eq⟩ := tauOf_attained hGk (dropSubset k A)
    obtain ⟨u, hu, rfl⟩ := hloc.1 g hg
    rw [← hg_eq, subsetSum_dropCoord k u A hk]
    exact tauOf_le hG A u hu
  have hle2 : tauOf Gk hGk (dropSubset k A) ≤ tauOf G hG A := by
    obtain ⟨u, hu, hu_eq⟩ := tauOf_attained hG A
    obtain ⟨g, hg, hgle⟩ := hloc.2 u hu
    calc tauOf Gk hGk (dropSubset k A)
        ≤ subsetSum g (dropSubset k A) := tauOf_le hGk _ g hg
      _ ≤ subsetSum (dropCoord k u) (dropSubset k A) := subsetSum_mono_vec hgle _
      _ = subsetSum u A := subsetSum_dropCoord k u A hk
      _ = tauOf G hG A := hu_eq
  omega

/-- T09: Universal all-n Supermodular Gluing Theorem. -/
theorem supermodular_gluing {n d : Nat} {G : List (ExpVec (n + 1))} (hG : G ≠ [])
    (hdeg : ∀ u ∈ G, vecDeg u = d)
    (hlocs : ∀ k : Fin (n + 1), ∃ (dk : Nat) (Gk : List (ExpVec n)),
      IsLocAt G k Gk ∧ IsPolymatroidList dk Gk) :
    IsSupermodular (tauOf G hG) ∧ IsSubmodular (rhoOf G hG) := by
  have hsup : IsSupermodular (tauOf G hG) := by
    intro A B
    by_cases hall : ∃ k : Fin (n + 1), sunion A B k = false
    · obtain ⟨k, hkAB⟩ := hall
      have hkA : A k = false := by
        cases h : A k
        · rfl
        · simp [sunion, h] at hkAB
      have hkB : B k = false := by
        cases h : B k
        · rfl
        · simp [sunion, h] at hkAB
      have hkI : sinter A B k = false := by simp [sinter, hkA]
      obtain ⟨dk, Gk, hloc, hPk⟩ := hlocs k
      have hsup_k := exchange_implies_supermodular hPk (dropSubset k A) (dropSubset k B)
      have hU : sunion (dropSubset k A) (dropSubset k B) = dropSubset k (sunion A B) := rfl
      have hI : sinter (dropSubset k A) (dropSubset k B) = dropSubset k (sinter A B) := rfl
      rw [hU, hI] at hsup_k
      rw [tau_localization_eq hG hPk.1 hloc A hkA,
          tau_localization_eq hG hPk.1 hloc B hkB,
          tau_localization_eq hG hPk.1 hloc (sunion A B) hkAB,
          tau_localization_eq hG hPk.1 hloc (sinter A B) hkI] at hsup_k
      exact hsup_k
    · have hfull : sunion A B = sfull := by
        funext k
        cases h : sunion A B k
        · exact absurd ⟨k, h⟩ hall
        · rfl
      obtain ⟨u, hu, hu_inter⟩ := tauOf_attained hG (sinter A B)
      have hmod := subsetSum_modular u A B
      have h1 := tauOf_le hG A u hu
      have h2 := tauOf_le hG B u hu
      have h3 : tauOf G hG sfull = d := by
        obtain ⟨v, hv, hv_eq⟩ := tauOf_attained hG sfull
        rw [← hv_eq, subsetSum_full, hdeg v hv]
      rw [hfull, h3]
      rw [hfull, subsetSum_full, hdeg u hu, hu_inter] at hmod
      omega
  refine ⟨hsup, ?_⟩
  intro X Y
  have h1 := hsup (scompl X) (scompl Y)
  have r1 := rho_tau_compl hG hdeg X
  have r2 := rho_tau_compl hG hdeg Y
  have r3 := rho_tau_compl hG hdeg (sunion X Y)
  have r4 := rho_tau_compl hG hdeg (sinter X Y)
  have hdm1 : sunion (scompl X) (scompl Y) = scompl (sinter X Y) := by
    funext i; simp only [sunion, scompl, sinter]; cases X i <;> cases Y i <;> rfl
  have hdm2 : sinter (scompl X) (scompl Y) = scompl (sunion X Y) := by
    funext i; simp only [sinter, scompl, sunion]; cases X i <;> cases Y i <;> rfl
  rw [hdm1, hdm2] at h1
  omega

/-- T10: Universal all-n Main Combinatorial Theorem (Inductive Step of Bandari-Herzog Conjecture 2.9). -/
theorem gluing_saturation_is_polymatroidal {n d : Nat} {G : List (ExpVec (n + 1))} (hG : G ≠ [])
    (hdeg : ∀ u ∈ G, vecDeg u = d)
    (hlocs : ∀ k : Fin (n + 1), ∃ (dk : Nat) (Gk : List (ExpVec n)),
      IsLocAt G k Gk ∧ IsPolymatroidList dk Gk)
    (hsat : ∀ u : ExpVec (n + 1), vecDeg u = d →
      (∀ (k : Fin (n + 1)) (Gk : List (ExpVec n)), IsLocAt G k Gk → InIdeal Gk (dropCoord k u)) →
      u ∈ G) :
    IsPolymatroidList d G := by
  have ⟨_, hsub⟩ := supermodular_gluing hG hdeg hlocs
  have hrho0 : rhoOf G hG sempty = 0 := rhoOf_empty hG
  have hrhof : rhoOf G hG sfull = d := rhoOf_full hG hdeg
  have hiff : ∀ u : ExpVec (n + 1), u ∈ G ↔ BaseSet (rhoOf G hG) u := by
    intro u
    constructor
    · intro hu
      exact ⟨by rw [hrhof]; exact hdeg u hu, fun S => rhoOf_ge hG S u hu⟩
    · intro hbu
      have hudeg : vecDeg u = d := by rw [← hrhof]; exact hbu.1
      apply hsat u hudeg
      intro k Gk hloc
      obtain ⟨dk, Gk', hloc', hPk'⟩ := hlocs k
      have hin' : InIdeal Gk' (dropCoord k u) := by
        rw [InIdeal, exchange_implies_upper_set hPk']
        intro S
        let A : Subset (n + 1) := fun i =>
          (allFin n).any (fun j => decide (skipIdx k j = i) && S j)
        have hAk : A k = false := by
          cases h : A k
          · rfl
          · exfalso
            simp only [A, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨j, _, hjeq, _⟩ := h
            exact skipIdx_ne k j hjeq
        have hdropA : dropSubset k A = S := by
          funext j
          unfold dropSubset
          simp only [A]
          cases hSj : S j
          · cases h : (allFin n).any (fun j' => decide (skipIdx k j' = skipIdx k j) && S j')
            · rfl
            · exfalso
              simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
              obtain ⟨j', _, heq, hSj'⟩ := h
              have := skipIdx_inj heq
              subst this; rw [hSj] at hSj'; cases hSj'
          · rw [List.any_eq_true]
            exact ⟨j, mem_allFin j, by simp [hSj]⟩
        rw [← hdropA, tau_localization_eq hG hPk'.1 hloc' A hAk, subsetSum_dropCoord k u A hAk]
        have h1 := subsetSum_compl u (scompl A)
        have hcA : scompl (scompl A) = A := by funext i; simp [scompl]
        rw [hcA, hudeg] at h1
        have h2 := rho_tau_compl hG hdeg (scompl A)
        rw [hcA] at h2
        have h3 := hbu.2 (scompl A)
        omega
      obtain ⟨g', hg', hg'le⟩ := hin'
      obtain ⟨v, hv, rfl⟩ := hloc'.1 g' hg'
      obtain ⟨g, hg, hgle⟩ := hloc.2 v hv
      exact ⟨g, hg, fun i => Nat.le_trans (hgle i) (hg'le i)⟩
  refine ⟨hG, hdeg, ?_⟩
  have hex := submodular_implies_exchange hsub hrho0
  intro u v hu hv i hi
  obtain ⟨j, hj, hmem⟩ := hex u v ((hiff u).mp hu) ((hiff v).mp hv) i hi
  exact ⟨j, hj, (hiff _).mpr hmem⟩

/-- Base case n = 1: every nonempty homogeneous ideal in K[x_1] is polymatroidal. -/
theorem base_case_one (d : Nat) (G : List (ExpVec 1)) (hG : G ≠ [])
    (hdeg : ∀ u ∈ G, vecDeg u = d) :
    IsPolymatroidList d G := by
  refine ⟨hG, hdeg, ?_⟩
  intro u v hu hv i hi
  have hi0 : i = 0 := fin_eq_zero_of_one i
  subst hi0
  have h1 := hdeg u hu
  have h2 := hdeg v hv
  simp [vecDeg, finSum] at h1 h2
  exfalso; omega

/-- T11: Single-variable localization preserves polymatroidality. -/
theorem loc_of_polymatroid_is_polymatroid {n d dk : Nat}
    {G : List (ExpVec (n + 1))} (hP : IsPolymatroidList d G)
    {k : Fin (n + 1)} {Gk : List (ExpVec n)} (hGk : Gk ≠ [])
    (hloc : IsLocAt G k Gk) (hdegk : ∀ g ∈ Gk, vecDeg g = dk) :
    IsPolymatroidList dk Gk := by
  refine ⟨hGk, hdegk, ?_⟩
  intro g1 g2 hg1 hg2 i hi
  obtain ⟨u1, hu1, rfl⟩ := hloc.1 g1 hg1
  obtain ⟨u2, hu2, rfl⟩ := hloc.1 g2 hg2
  have hsum_drop : ∀ u : ExpVec (n + 1), vecDeg (dropCoord k u) + u k = vecDeg u := by
    intro u
    have h1 := subsetSum_dropCoord k u (serase k sfull) (by simp [serase])
    have hdrop : dropSubset k (serase k sfull) = sfull := by
      funext j
      simp [dropSubset, serase, sfull, skipIdx_ne]
    rw [hdrop, subsetSum_full] at h1
    rw [h1]
    have h2 := subsetSum_compl u (serase k sfull)
    have hsc : subsetSum u (scompl (serase k sfull)) = u k := by
      unfold subsetSum scompl serase sfull
      rw [finSum_congr (g := fun r => if r = k then u k else 0)]
      · exact finSum_single k (u k)
      · intro r
        by_cases hrk : r = k
        · subst hrk; simp
        · simp [hrk]
    rw [hsc] at h2
    exact h2
  have hu1k : u1 k = u2 k := by
    have a := hsum_drop u1; have b := hsum_drop u2
    rw [hdegk _ hg1, hP.2.1 u1 hu1] at a
    rw [hdegk _ hg2, hP.2.1 u2 hu2] at b
    omega
  have hi' : u2 (skipIdx k i) < u1 (skipIdx k i) := hi
  obtain ⟨j', hj', hu'_mem⟩ := hP.2.2 u1 u2 hu1 hu2 (skipIdx k i) hi'
  have hjne : j' ≠ k := by intro heq; subst heq; omega
  obtain ⟨j, rfl⟩ := exists_skipIdx_eq k j' hjne
  refine ⟨j, hj', ?_⟩
  have hne' : skipIdx k i ≠ skipIdx k j := by intro heq; rw [heq] at hi'; omega
  have hne_ij : i ≠ j := fun h => hne' (congrArg (skipIdx k) h)
  have hdrop_eq : dropCoord k (exchangeVec u1 (skipIdx k i) (skipIdx k j)) =
      exchangeVec (dropCoord k u1) i j := by
    funext r
    simp only [dropCoord, exchangeVec]
    by_cases hri : r = i
    · subst hri; simp
    · have hne1 : skipIdx k r ≠ skipIdx k i := fun h => hri (skipIdx_inj h)
      by_cases hrj : r = j
      · subst hrj; simp [hri, hne1]
      · have hne2 : skipIdx k r ≠ skipIdx k j := fun h => hrj (skipIdx_inj h)
        simp [hri, hrj, hne1, hne2]
  obtain ⟨g, hg, hgle⟩ := hloc.2 (exchangeVec u1 (skipIdx k i) (skipIdx k j)) hu'_mem
  have hdeg_drop : vecDeg (dropCoord k (exchangeVec u1 (skipIdx k i) (skipIdx k j))) = dk := by
    rw [hdrop_eq, vecDeg_exchangeVec (dropCoord k u1) hne_ij (by omega)]
    exact hdegk _ hg1
  have heq_g : g = dropCoord k (exchangeVec u1 (skipIdx k i) (skipIdx k j)) := by
    funext r
    by_cases hlt : g r < dropCoord k (exchangeVec u1 (skipIdx k i) (skipIdx k j)) r
    · exfalso
      have hlt_deg := finSum_lt_of_le_exists_lt hgle ⟨r, hlt⟩
      have hdg := hdegk g hg
      unfold vecDeg at hdg hdeg_drop
      omega
    · have := hgle r; omega
  rw [← hdrop_eq, ← heq_g]
  exact hg

/-- T12: Universal all-(n, d, r) Bandari-Herzog Statement (*) & Bandari (2024). -/
theorem times_m_power_polymatroidal {n d r : Nat} {G Gmr : List (ExpVec (n + 1))}
    (hG : G ≠ []) (hdeg : ∀ u ∈ G, vecDeg u = d)
    (hPmr : IsPolymatroidList (d + r) Gmr)
    (hsame_loc : ∀ k : Fin (n + 1), ∃ (dk : Nat) (Gk : List (ExpVec n)),
      Gk ≠ [] ∧ IsLocAt G k Gk ∧ IsLocAt Gmr k Gk ∧ (∀ g ∈ Gk, vecDeg g = dk))
    (hsat : ∀ u : ExpVec (n + 1), vecDeg u = d →
      (∀ (k : Fin (n + 1)) (Gk : List (ExpVec n)), IsLocAt G k Gk → InIdeal Gk (dropCoord k u)) →
      u ∈ G) :
    IsPolymatroidList d G := by
  apply gluing_saturation_is_polymatroidal hG hdeg _ hsat
  intro k
  obtain ⟨dk, Gk, hGk_ne, hlocG, hlocGmr, hdegk⟩ := hsame_loc k
  exact ⟨dk, Gk, hlocG, loc_of_polymatroid_is_polymatroid hPmr hGk_ne hlocGmr hdegk⟩

/-! ## Section 6: Koszul Hollow-Simplex Obstruction & All-Dimension Sharpness Families -/

/-- Upper Koszul simplicial complex K^a(I) = { F : a ≥ e_F ∧ a - e_F ∈ I }. -/
def InKoszulComplex {n : Nat} (I : ExpVec n → Prop) (a : ExpVec n) (F : Subset n) : Prop :=
  (∀ i : Fin n, F i = true → 1 ≤ a i) ∧
  I (fun i => if F i then a i - 1 else a i)

/-- Saturation membership: w ∈ I^{sat} iff ∃ N, ∀ v, deg v = N → w + v ∈ I. -/
def InSat {n : Nat} (I : ExpVec n → Prop) (w : ExpVec n) : Prop :=
  ∃ N : Nat, ∀ v : ExpVec n, vecDeg v = N → I (vecAdd w v)

def IsMonomialIdeal {n : Nat} (I : ExpVec n → Prop) : Prop :=
  ∀ u v : ExpVec n, I u → vecLe u v → I v

/-- T13: Universal all-n Koszul Hollow-Simplex Obstruction Theorem. -/
theorem koszul_hollow_simplex_witness {n d : Nat} {I : ExpVec n → Prop}
    (hI : IsMonomialIdeal I) (hdec : ∀ u, Decidable (I u))
    {w : ExpVec n} (hw_sat : InSat I w) (hw_not : ¬ I w) (hw_deg : d ≤ vecDeg w) :
    ∃ w' : ExpVec n, d ≤ vecDeg w' ∧ ¬ I w' ∧
      (¬ InKoszulComplex I (fun i => w' i + 1) sfull ∧
       ∀ F : Subset n, F ≠ sfull → InKoszulComplex I (fun i => w' i + 1) F) := by
  obtain ⟨N, hN⟩ := hw_sat
  suffices hstep : ∀ m : Nat, ∀ u : ExpVec n,
      d ≤ vecDeg u → ¬ I u → (∀ v : ExpVec n, vecDeg v = m → I (vecAdd u v)) →
      ∃ w' : ExpVec n, d ≤ vecDeg w' ∧ ¬ I w' ∧ (∀ i : Fin n, I (vecAdd w' (unitVec i))) by
    obtain ⟨w', hdeg', hnot', hstep_all⟩ := hstep N w hw_deg hw_not hN
    refine ⟨w', hdeg', hnot', ?_, ?_⟩
    · intro hfull
      have h2 := hfull.2
      have heq : (fun i => if sfull i then (w' i + 1) - 1 else w' i + 1) = w' := by
        funext i; simp [sfull]
      rw [heq] at h2
      exact hnot' h2
    · intro F hFne
      refine ⟨fun i _ => Nat.succ_le_succ (Nat.zero_le _), ?_⟩
      have hex : ∃ i : Fin n, F i = false := by
        by_cases h : (allFin n).any (fun i => !(F i)) = true
        · rw [List.any_eq_true] at h
          obtain ⟨i, _, hi⟩ := h
          cases hFi : F i
          · exact ⟨i, hFi⟩
          · rw [hFi] at hi; cases hi
        · exfalso
          apply hFne
          funext i
          cases hFi : F i
          · exfalso; apply h
            rw [List.any_eq_true]
            exact ⟨i, mem_allFin i, by simp [hFi]⟩
          · rfl
      obtain ⟨i0, hi0⟩ := hex
      apply hI (vecAdd w' (unitVec i0)) _ (hstep_all i0)
      intro k
      unfold vecAdd unitVec
      by_cases hk : k = i0
      · subst hk; simp [hi0]
      · simp only [hk, ↓reduceIte, Nat.add_zero]
        cases F k <;> simp
  intro m
  induction m with
  | zero =>
    intro u _ hu h0
    exfalso
    have hzero : I (vecAdd u (fun _ => 0)) := h0 (fun _ => 0) (finSum_zero n)
    have heq : vecAdd u (fun _ => 0) = u := by funext i; simp [vecAdd]
    rw [heq] at hzero
    exact hu hzero
  | succ m' ih =>
    intro u hdu hu hm
    by_cases hex : (allFin n).any (fun i => !decide (I (vecAdd u (unitVec i)))) = true
    · rw [List.any_eq_true] at hex
      obtain ⟨i, _, hi⟩ := hex
      have hnot_ui : ¬ I (vecAdd u (unitVec i)) := by
        intro hmem; simp [hmem] at hi
      have hdeg_ui : d ≤ vecDeg (vecAdd u (unitVec i)) := by
        unfold vecDeg vecAdd unitVec
        rw [finSum_add, finSum_single]
        unfold vecDeg at hdu; omega
      apply ih (vecAdd u (unitVec i)) hdeg_ui hnot_ui
      intro v hv
      have heq : vecAdd (vecAdd u (unitVec i)) v = vecAdd u (vecAdd (unitVec i) v) := by
        funext k; simp [vecAdd]; omega
      rw [heq]
      apply hm
      unfold vecDeg vecAdd unitVec
      rw [finSum_add, finSum_single]
      unfold vecDeg at hv; omega
    · refine ⟨u, hdu, hu, ?_⟩
      intro i
      by_cases hmem : I (vecAdd u (unitVec i))
      · exact hmem
      · exfalso; apply hex
        rw [List.any_eq_true]
        exact ⟨i, mem_allFin i, by simp [hmem]⟩

/-- Family A (all n ≥ 3): I_n generated by all degree-n monomials except x_1...x_n. -/
def FamilyAGen (n : Nat) (u : ExpVec n) : Prop :=
  vecDeg u = n ∧ u ≠ fun _ => 1

/-- T14a: Universal all-(n ≥ 3) non-polymatroidality of Family A (I_n). -/
theorem family_A_non_polymatroidal (n : Nat) (hn : 3 ≤ n) :
    ¬ HasExchange (FamilyAGen n) := by
  intro hex
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  let u : ExpVec n := fun k => if k = i0 then 2 else if k = i1 then 0 else 1
  let v : ExpVec n := fun k => if k = i0 then 0 else if k = i1 then 2 else 1
  have hones : vecDeg (fun _ : Fin n => 1) = n := finSum_ones n
  have hsum_u : vecDeg u = n := by
    have h1 : vecDeg u + 1 = vecDeg (fun _ : Fin n => 1) + 1 := by
      have hL : vecDeg u + 1 = finSum n (fun k => u k + (if k = i1 then 1 else 0)) := by
        rw [finSum_add, finSum_single]; rfl
      have hR : vecDeg (fun _ : Fin n => 1) + 1 = finSum n (fun k => 1 + (if k = i0 then 1 else 0)) := by
        rw [finSum_add, finSum_single]; rfl
      rw [hL, hR]
      apply finSum_congr
      intro k
      by_cases h0 : k = i0
      · subst h0; simp [u, h01]
      · by_cases h1k : k = i1
        · subst h1k; simp [u, h01.symm]
        · simp [u, h0, h1k]
    omega
  have hsum_v : vecDeg v = n := by
    have h1 : vecDeg v + 1 = vecDeg (fun _ : Fin n => 1) + 1 := by
      have hL : vecDeg v + 1 = finSum n (fun k => v k + (if k = i0 then 1 else 0)) := by
        rw [finSum_add, finSum_single]; rfl
      have hR : vecDeg (fun _ : Fin n => 1) + 1 = finSum n (fun k => 1 + (if k = i1 then 1 else 0)) := by
        rw [finSum_add, finSum_single]; rfl
      rw [hL, hR]
      apply finSum_congr
      intro k
      by_cases h0 : k = i0
      · subst h0; simp [v, h01]
      · by_cases h1k : k = i1
        · subst h1k; simp [v, h01.symm]
        · simp [v, h0, h1k]
    omega
  have hu : FamilyAGen n u := ⟨hsum_u, fun h => by have := congrFun h i0; simp [u] at this⟩
  have hv : FamilyAGen n v := ⟨hsum_v, fun h => by have := congrFun h i0; simp [v] at this⟩
  have hi : v i0 < u i0 := by simp [u, v]
  obtain ⟨j, hj, hmem⟩ := hex u v hu hv i0 hi
  have hj1 : j = i1 := by
    by_cases h1j : j = i1
    · exact h1j
    · exfalso
      by_cases h0j : j = i0
      · subst h0j; simp [u, v] at hj
      · simp [u, v, h0j, h1j] at hj
  subst hj1
  apply hmem.2
  funext k
  unfold exchangeVec
  by_cases h0 : k = i0
  · subst h0; simp [u]
  · by_cases h1k : k = i1
    · subst h1k; simp [u, h01.symm]
    · simp [u, h0, h1k]

/-- T14b: Every pure power x_k^n lies in FamilyAGen n for all n ≥ 3,
    and K^{2·1}(I_n) = ∂Δ^{n-1}. -/
theorem family_A_pure_power_and_koszul (n : Nat) (hn : 3 ≤ n) :
    (∀ k : Fin n, FamilyAGen n (fun i => if i = k then n else 0)) ∧
    let In : ExpVec n → Prop := fun w => ∃ g, FamilyAGen n g ∧ vecLe g w
    let a : ExpVec n := fun _ => 2
    (¬ InKoszulComplex In a sfull ∧ ∀ F : Subset n, F ≠ sfull → InKoszulComplex In a F) := by
  have hones : finSum n (fun _ => 1) = n := finSum_ones n
  constructor
  · intro k
    refine ⟨finSum_single k n, fun h => ?_⟩
    have := congrFun h k
    simp at this; omega
  · dsimp only
    constructor
    · intro hfull
      obtain ⟨g, hg, hle⟩ := hfull.2
      have hle1 : ∀ i, g i ≤ 1 := by
        intro i; have := hle i; simp [sfull] at this; exact this
      have heq : g = fun _ => 1 := by
        funext i
        by_cases hlt : g i < 1
        · exfalso
          have hsum_lt := finSum_lt_of_le_exists_lt hle1 ⟨i, hlt⟩
          have := hg.1
          unfold vecDeg at this; omega
        · have := hle1 i; omega
      exact hg.2 heq
    · intro F hFne
      refine ⟨fun _ _ => Nat.le_succ 1, ?_⟩
      have hex : ∃ k : Fin n, F k = false := by
        by_cases h : (allFin n).any (fun i => !(F i)) = true
        · rw [List.any_eq_true] at h
          obtain ⟨k, _, hk⟩ := h
          cases hFk : F k
          · exact ⟨k, hFk⟩
          · rw [hFk] at hk; cases hk
        · exfalso; apply hFne; funext i
          cases hFi : F i
          · exfalso; apply h; rw [List.any_eq_true]; exact ⟨i, mem_allFin i, by simp [hFi]⟩
          · rfl
      obtain ⟨k0, hk0⟩ := hex
      let k1 : Fin n := if k0.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hne01 : k0 ≠ k1 := by
        intro heq
        have hv := congrArg Fin.val heq
        simp only [k1] at hv
        split at hv
        · rename_i h0; simp at hv; omega
        · rename_i h0; simp at hv; exact h0 hv
      let g : ExpVec n := fun i => if i = k0 then 2 else if i = k1 then 0 else 1
      refine ⟨g, ⟨?_, fun h => by have := congrFun h k0; simp [g] at this⟩, ?_⟩
      · have h1 : vecDeg g + 1 = vecDeg (fun _ : Fin n => 1) + 1 := by
          have hL : vecDeg g + 1 = finSum n (fun i => g i + (if i = k1 then 1 else 0)) := by
            rw [finSum_add, finSum_single]; rfl
          have hR : vecDeg (fun _ : Fin n => 1) + 1 = finSum n (fun i => 1 + (if i = k0 then 1 else 0)) := by
            rw [finSum_add, finSum_single]; rfl
          rw [hL, hR]; apply finSum_congr; intro i
          by_cases h0 : i = k0
          · subst h0; simp [g, hne01]
          · by_cases h1i : i = k1
            · subst h1i; simp [g, hne01.symm]
            · simp [g, h0, h1i]
        have hones' : vecDeg (fun _ : Fin n => 1) = n := finSum_ones n
        omega
      · intro i
        by_cases h0 : i = k0
        · subst h0; simp [g, hk0]
        · by_cases h1i : i = k1
          · subst h1i; simp [g, hne01.symm]
          · simp only [g, h0, h1i, ↓reduceIte]
            cases F i <;> simp

/-- Family B (all n ≥ 4): L_n generalizing Bandari-Herzog Example 2.10(b). -/
def isY {n : Nat} (i : Fin n) : Bool :=
  decide (i.val = 0 ∨ 4 ≤ i.val)

def FamilyBGen (n : Nat) (hn : 4 ≤ n) (u : ExpVec n) : Prop :=
  vecDeg u = 3 ∧
  let dY := subsetSum u isY
  let u2 := u ⟨1, by omega⟩
  let u3 := u ⟨2, by omega⟩
  let u4 := u ⟨3, by omega⟩
  (dY = 3) ∨
  (dY = 2) ∨
  (dY = 1 ∧ u3 = 1 ∧ (u2 = 1 ∨ u4 = 1)) ∨
  (dY = 0 ∧ u2 = 1 ∧ u3 = 1 ∧ u4 = 1)

/-- T15: Universal all-(n ≥ 4) non-polymatroidality of Family B (L_n). -/
theorem family_B_non_polymatroidal (n : Nat) (hn : 4 ≤ n) :
    ¬ HasExchange (FamilyBGen n hn) := by
  intro hex
  let i1 : Fin n := ⟨0, by omega⟩
  let i2 : Fin n := ⟨1, by omega⟩
  let i3 : Fin n := ⟨2, by omega⟩
  let i4 : Fin n := ⟨3, by omega⟩
  have h12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i1, i2] at this
  have h13 : i1 ≠ i3 := by intro h; have := congrArg Fin.val h; simp [i1, i3] at this
  have h14 : i1 ≠ i4 := by intro h; have := congrArg Fin.val h; simp [i1, i4] at this
  have h23 : i2 ≠ i3 := by intro h; have := congrArg Fin.val h; simp [i2, i3] at this
  have h24 : i2 ≠ i4 := by intro h; have := congrArg Fin.val h; simp [i2, i4] at this
  have h34 : i3 ≠ i4 := by intro h; have := congrArg Fin.val h; simp [i3, i4] at this
  let u : ExpVec n := fun k => if k = i2 ∨ k = i3 ∨ k = i4 then 1 else 0
  let v : ExpVec n := fun k => if k = i1 then 3 else 0
  have hu_deg : vecDeg u = 3 := by
    have heq : u = fun k => (if k = i2 then 1 else 0) + ((if k = i3 then 1 else 0) + (if k = i4 then 1 else 0)) := by
      funext k
      by_cases h2 : k = i2
      · subst h2; simp [u, h23, h24]
      · by_cases h3 : k = i3
        · subst h3; simp [u, h23.symm, h34]
        · by_cases h4 : k = i4
          · subst h4; simp [u, h24.symm, h34.symm]
          · simp [u, h2, h3, h4]
    unfold vecDeg; rw [heq, finSum_add, finSum_add, finSum_single, finSum_single, finSum_single]
  have hu_dY : subsetSum u isY = 0 := by
    unfold subsetSum
    rw [finSum_congr (g := fun _ => 0)]
    · exact finSum_zero n
    · intro k
      by_cases h2 : k = i2
      · subst h2; simp [isY, i2]
      · by_cases h3 : k = i3
        · subst h3; simp [isY, i3]
        · by_cases h4 : k = i4
          · subst h4; simp [isY, i4]
          · simp [u, h2, h3, h4]
  have hu : FamilyBGen n hn u := by
    refine ⟨hu_deg, Or.inr (Or.inr (Or.inr ⟨hu_dY, ?_, ?_, ?_⟩))⟩
    · simp [u, i2]
    · simp [u, i3]
    · simp [u, i4]
  have hv_deg : vecDeg v = 3 := finSum_single i1 3
  have hv_dY : subsetSum v isY = 3 := by
    unfold subsetSum
    rw [finSum_congr (g := fun k => if k = i1 then 3 else 0)]
    · exact finSum_single i1 3
    · intro k
      by_cases h1 : k = i1
      · subst h1; simp [v, isY, i1]
      · simp [v, h1]
  have hv : FamilyBGen n hn v := ⟨hv_deg, Or.inl hv_dY⟩
  have hi : v i3 < u i3 := by simp [u, v, h13.symm]
  obtain ⟨j, hj, hmem⟩ := hex u v hu hv i3 hi
  have hj1 : j = i1 := by
    by_cases h1j : j = i1
    · exact h1j
    · exfalso; simp [u, v, h1j] at hj
  subst hj1
  have hw_u3 : exchangeVec u i3 i1 ⟨2, by omega⟩ = 0 := by
    change exchangeVec u i3 i1 i3 = 0
    simp [exchangeVec, u]
  have hw_dY : subsetSum (exchangeVec u i3 i1) isY = 1 := by
    unfold subsetSum
    rw [finSum_congr (g := fun k => if k = i1 then 1 else 0)]
    · exact finSum_single i1 1
    · intro k
      by_cases h1 : k = i1
      · subst h1; simp [exchangeVec, u, isY, i1, h12, h13, h14]
      · by_cases h2 : k = i2
        · subst h2; simp [isY, i2, h12.symm]
        · by_cases h3 : k = i3
          · subst h3; simp [isY, i3, h13.symm]
          · by_cases h4 : k = i4
            · subst h4; simp [isY, i4, h14.symm]
            · simp [exchangeVec, u, h1, h2, h3, h4]
  rcases hmem.2 with h3 | h2 | ⟨_, h3eq, _⟩ | ⟨h0, _, _, _⟩
  · omega
  · omega
  · omega
  · omega

end BandariHerzog
