/-
  Machine-checked proof of sat*(n, N) >= ceil((n + 6) / 2) for all n >= 3.

  Standalone Lean 4.37.1 proof (-DautoImplicit=false, zero imports, zero Mathlib,
  zero Std, zero sorry, zero native_decide; standard axioms only:
  propext, Classical.choice, Quot.sound).

  Prior art:
  - Ferrara, Kay, Kramer, Martin, Reiniger, Smith, Sullivan (2017):
    log2(n) <= sat*(n, N) <= 2n (arXiv:1701.03010).
  - Ivan (2020): sqrt(n) <= sat*(n, N) (arXiv:2003.01621).
  - Freschi, Piga, Sharifzadeh, Treglown (2022/2023): 2*sqrt(n) <= sat*(n, N)
    (arXiv:2207.03974).
  - Ivan and Wang (2025, SIAM J. Discrete Math., arXiv:2511.08965v2):
    sat*(n, N) >= (n + 6) / 4, establishing linearity via butterfly midpoints
    and universal component points.

  This proof builds on the butterfly-midpoint and universal-point framework of
  Ivan and Wang (arXiv:2511.08965v2) and tightens the lower bound from
  (n + 6) / 4 to (n + |G| + 5) / 2 >= (n + 6) / 2 for all n >= 3 (a 2x
  unconditional improvement over arXiv:2511.08965v2, and >= n + 3 whenever
  F \ {empty, [n]} is connected):
  1. Given a connected component G of F \ {empty, [n]}, choose a minimal
     universal midpoint M in G and a dual minimal universal midpoint M' in G'
     satisfying M subseteq [n] \ M'.
  2. For each bad singleton i in [n] \ M (where M u {i} is not in F and is
     maximal in some N of F u {M u {i}}), the witness X_i satisfies
     X_i subset M u {i}, X_i incomparable to M, and i in X_i; hence X_i lies
     strictly outside G u {empty, [n]} (so |I_bad^+| <= |F| - |G| - 2), and
     dually |I_bad^- intersect M| <= |F| - |G| - 2.
  3. For each remaining singleton i in [n] \ M (with M u {i} != [n]), the
     infinite-descent argument of Proposition 8 yields an i-edge
     (S_i, S_i u {i}) with BOTH endpoints inside G (and dually inside G for
     each remaining j in M).
  4. The disjoint-color forest bound inside G gives |E_G| <= |G| - 1, yielding
     n - 2 * (|F| - |G| - 2) <= |G| - 1, i.e., 2 * |F| >= n + |G| + 5 >= n + 6
     (with |M| = 1 and |M'| = 1 giving |F| >= n + 2 directly, so
     2 * |F| >= 2n + 4 >= n + 6 for all n >= 3).

  Main theorems:
  - NPosetSat.isN_gives_embedding: exact injective order-embedding of N.
  - NPosetSat.sat_N_ge_half_n_G_add_5: for all n >= 3 and N-saturated F,
      exists X0, 1 <= |G| and |G| + 2 <= |F| and n + |G| + 5 <= 2 * |F|
      (where G = compList F X0).
  - NPosetSat.sat_N_ge_half_n_add_3: for all n >= 3 and N-saturated F,
      n + 6 <= 2 * |F|.
  - NPosetSat.connected_sat_N_ge_n_add_3: for all n >= 3 and N-saturated F
      whose comparability graph on F \ {empty, [n]} is connected,
      n + 3 <= |F|.

  Author: Jarett Dunn (@staccoverflow)
  License: MIT
-/

namespace NPosetSat

-- Small Init-only List.Nodup helpers
theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y)
    {l : List α} (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    have ⟨han, has⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, ih has⟩
    intro hm
    obtain ⟨x, hx, heq⟩ := List.mem_map.mp hm
    exact han (hinj x a heq ▸ hx)

theorem nodup_filter_ok {α : Type} (p : α → Bool) {l : List α} (hnd : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    have ⟨han, has⟩ := List.nodup_cons.mp hnd
    simp only [List.filter_cons]
    cases p a
    · exact ih has
    · exact List.nodup_cons.mpr ⟨fun hm => han (List.mem_filter.mp hm).1, ih has⟩

theorem nodup_erase_ok {α : Type} [BEq α] [LawfulBEq α] (a : α) {l : List α} (hnd : l.Nodup) :
    (l.erase a).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have ⟨hxn, hxs⟩ := List.nodup_cons.mp hnd
    simp only [List.erase_cons]
    by_cases hxa : x == a
    · simp [hxa]; exact hxs
    · simp [hxa]
      exact ⟨fun hm => hxn (List.mem_of_mem_erase hm), ih hxs⟩

theorem length_erase_pos {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a : α} (h : a ∈ l) :
    (l.erase a).length + 1 = l.length := by
  have h1 := List.length_erase_of_mem h
  have h2 : 0 < l.length := List.length_pos_of_mem h
  omega

-- ============================================================================
-- Section 1: Subsets of [n], inclusion, incomparability, and the poset N
-- ============================================================================

abbrev SetN (n : Nat) := Fin n → Bool

def sEmpty (n : Nat) : SetN n := fun _ => false
def sFull (n : Nat) : SetN n := fun _ => true
def sSingle {n : Nat} (i : Fin n) : SetN n := fun k => decide (k = i)
def sCompl {n : Nat} (A : SetN n) : SetN n := fun k => !(A k)
def sUnion {n : Nat} (A B : SetN n) : SetN n := fun k => A k || B k
def sInter {n : Nat} (A B : SetN n) : SetN n := fun k => A k && B k
def sInsert {n : Nat} (A : SetN n) (i : Fin n) : SetN n := fun k => if k = i then true else A k
def sErase {n : Nat} (A : SetN n) (i : Fin n) : SetN n := fun k => if k = i then false else A k

def sub {n : Nat} (A B : SetN n) : Prop := ∀ k : Fin n, A k = true → B k = true
def ssub {n : Nat} (A B : SetN n) : Prop := sub A B ∧ A ≠ B
def comp {n : Nat} (A B : SetN n) : Prop := sub A B ∨ sub B A
def inc {n : Nat} (A B : SetN n) : Prop := ¬ sub A B ∧ ¬ sub B A

theorem sExt {n : Nat} {A B : SetN n} (h : ∀ k, A k = B k) : A = B := funext h

theorem sub_refl {n : Nat} (A : SetN n) : sub A A := fun _ h => h

theorem sub_trans {n : Nat} {A B C : SetN n} (h1 : sub A B) (h2 : sub B C) : sub A C :=
  fun k hk => h2 k (h1 k hk)

theorem sub_antisymm {n : Nat} {A B : SetN n} (h1 : sub A B) (h2 : sub B A) : A = B := by
  apply sExt
  intro k
  cases hA : A k <;> cases hB : B k
  · rfl
  · have := h2 k hB; rw [hA] at this; cases this
  · have := h1 k hA; rw [hB] at this; cases this
  · rfl

theorem eq_or_ssub_of_sub {n : Nat} {A B : SetN n} (h : sub A B) : A = B ∨ ssub A B := by
  by_cases heq : A = B
  · exact Or.inl heq
  · exact Or.inr ⟨h, heq⟩

theorem ssub_trans {n : Nat} {A B C : SetN n} (h1 : ssub A B) (h2 : ssub B C) : ssub A C :=
  ⟨sub_trans h1.1 h2.1, fun heq => h1.2 (sub_antisymm h1.1 (heq ▸ h2.1))⟩

theorem ssub_of_ssub_of_sub {n : Nat} {A B C : SetN n} (h1 : ssub A B) (h2 : sub B C) : ssub A C :=
  ⟨sub_trans h1.1 h2, fun heq => h1.2 (sub_antisymm h1.1 (heq ▸ h2))⟩

theorem ssub_of_sub_of_ssub {n : Nat} {A B C : SetN n} (h1 : sub A B) (h2 : ssub B C) : ssub A C :=
  ⟨sub_trans h1 h2.1, fun heq => h2.2 (sub_antisymm h2.1 (heq ▸ h1))⟩

theorem ssub_irrefl {n : Nat} (A : SetN n) : ¬ ssub A A := fun h => h.2 rfl

theorem ssub_asymm {n : Nat} {A B : SetN n} (h1 : ssub A B) (h2 : ssub B A) : False :=
  h1.2 (sub_antisymm h1.1 h2.1)

theorem ssub_ne {n : Nat} {A B : SetN n} (h : ssub A B) : A ≠ B := h.2

theorem inc_symm {n : Nat} {A B : SetN n} (h : inc A B) : inc B A := ⟨h.2, h.1⟩

theorem inc_ne {n : Nat} {A B : SetN n} (h : inc A B) : A ≠ B :=
  fun heq => h.1 (heq ▸ sub_refl A)

theorem inc_not_sub_left {n : Nat} {A B : SetN n} (h : inc A B) : ¬ sub A B := h.1
theorem inc_not_sub_right {n : Nat} {A B : SetN n} (h : inc A B) : ¬ sub B A := h.2
theorem inc_not_ssub_left {n : Nat} {A B : SetN n} (h : inc A B) : ¬ ssub A B := fun s => h.1 s.1
theorem inc_not_ssub_right {n : Nat} {A B : SetN n} (h : inc A B) : ¬ ssub B A := fun s => h.2 s.1

theorem trichotomy {n : Nat} (A B : SetN n) :
    A = B ∨ ssub A B ∨ ssub B A ∨ inc A B := by
  by_cases h1 : sub A B
  · by_cases h2 : sub B A
    · exact Or.inl (sub_antisymm h1 h2)
    · exact Or.inr (Or.inl ⟨h1, fun heq => h2 (heq ▸ sub_refl A)⟩)
  · by_cases h2 : sub B A
    · exact Or.inr (Or.inr (Or.inl ⟨h2, fun heq => h1 (heq ▸ sub_refl A)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))

theorem inc_or_comp {n : Nat} (A B : SetN n) : comp A B ∨ inc A B := by
  by_cases h1 : sub A B
  · exact Or.inl (Or.inl h1)
  · by_cases h2 : sub B A
    · exact Or.inl (Or.inr h2)
    · exact Or.inr ⟨h1, h2⟩

theorem not_sub_exists {n : Nat} {A B : SetN n} (h : ¬ sub A B) :
    ∃ k : Fin n, A k = true ∧ B k = false := by
  by_cases hex : ∃ k : Fin n, A k = true ∧ B k = false
  · exact hex
  · exfalso
    apply h
    intro k hk
    cases hB : B k
    · exact False.elim (hex ⟨k, hk, hB⟩)
    · rfl

theorem ssub_exists {n : Nat} {A B : SetN n} (h : ssub A B) :
    ∃ k : Fin n, A k = false ∧ B k = true := by
  obtain ⟨k, hBk, hAk⟩ := not_sub_exists (fun hBA => h.2 (sub_antisymm h.1 hBA))
  exact ⟨k, hAk, hBk⟩

theorem sub_empty {n : Nat} (A : SetN n) : sub (sEmpty n) A := by
  intro k hk; cases hk

theorem sub_full {n : Nat} (A : SetN n) : sub A (sFull n) := by
  intro k _; rfl

theorem ne_empty_of_inc {n : Nat} {A B : SetN n} (h : inc A B) : A ≠ sEmpty n :=
  fun heq => h.1 (heq ▸ sub_empty B)

theorem ne_full_of_inc {n : Nat} {A B : SetN n} (h : inc A B) : A ≠ sFull n :=
  fun heq => h.2 (heq ▸ sub_full B)

theorem ne_empty_of_true {n : Nat} {A : SetN n} {i : Fin n} (h : A i = true) : A ≠ sEmpty n := by
  intro heq; rw [heq] at h; cases h

theorem ne_full_of_false {n : Nat} {A : SetN n} {i : Fin n} (h : A i = false) : A ≠ sFull n := by
  intro heq; rw [heq] at h; cases h

theorem sCompl_invol {n : Nat} (A : SetN n) : sCompl (sCompl A) = A := by
  apply sExt; intro k; simp [sCompl]

theorem sCompl_inj {n : Nat} {A B : SetN n} (h : sCompl A = sCompl B) : A = B := by
  rw [← sCompl_invol A, ← sCompl_invol B, h]

theorem sCompl_empty (n : Nat) : sCompl (sEmpty n) = sFull n := rfl
theorem sCompl_full (n : Nat) : sCompl (sFull n) = sEmpty n := rfl

theorem sub_sCompl_iff {n : Nat} {A B : SetN n} : sub (sCompl B) (sCompl A) ↔ sub A B := by
  constructor
  · intro h k hk
    cases hB : B k
    · have : sCompl B k = true := by simp [sCompl, hB]
      have hA := h k this
      simp [sCompl, hk] at hA
    · rfl
  · intro h k hk
    cases hA : A k
    · simp [sCompl, hA]
    · have hB := h k hA
      simp [sCompl, hB] at hk

theorem ssub_sCompl_iff {n : Nat} {A B : SetN n} : ssub (sCompl B) (sCompl A) ↔ ssub A B := by
  constructor
  · intro ⟨hs, hne⟩
    exact ⟨sub_sCompl_iff.mp hs, fun heq => hne (by rw [heq])⟩
  · intro ⟨hs, hne⟩
    exact ⟨sub_sCompl_iff.mpr hs, fun heq => hne (sCompl_inj heq).symm⟩

theorem inc_sCompl_iff {n : Nat} {A B : SetN n} : inc (sCompl B) (sCompl A) ↔ inc A B := by
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨fun hs => h1 (sub_sCompl_iff.mpr hs), fun hs => h2 (sub_sCompl_iff.mpr hs)⟩
  · intro ⟨h1, h2⟩
    exact ⟨fun hs => h1 (sub_sCompl_iff.mp hs), fun hs => h2 (sub_sCompl_iff.mp hs)⟩

theorem comp_sCompl_iff {n : Nat} {A B : SetN n} : comp (sCompl A) (sCompl B) ↔ comp A B := by
  constructor
  · intro h
    cases h with
    | inl h1 => exact Or.inr (sub_sCompl_iff.mp h1)
    | inr h2 => exact Or.inl (sub_sCompl_iff.mp h2)
  · intro h
    cases h with
    | inl h1 => exact Or.inr (sub_sCompl_iff.mpr h1)
    | inr h2 => exact Or.inl (sub_sCompl_iff.mpr h2)

theorem sCompl_insert {n : Nat} (A : SetN n) (i : Fin n) :
    sCompl (sInsert A i) = sErase (sCompl A) i := by
  apply sExt; intro k
  by_cases hk : k = i <;> simp [sCompl, sInsert, sErase, hk]

theorem sCompl_erase {n : Nat} (A : SetN n) (i : Fin n) :
    sCompl (sErase A i) = sInsert (sCompl A) i := by
  apply sExt; intro k
  by_cases hk : k = i <;> simp [sCompl, sInsert, sErase, hk]

theorem sub_sUnion_left {n : Nat} (A B : SetN n) : sub A (sUnion A B) := by
  intro k hk; simp [sUnion, hk]
theorem sub_sUnion_right {n : Nat} (A B : SetN n) : sub B (sUnion A B) := by
  intro k hk; simp [sUnion, hk]
theorem sUnion_sub {n : Nat} {A B C : SetN n} (h1 : sub A C) (h2 : sub B C) :
    sub (sUnion A B) C := by
  intro k hk
  simp [sUnion] at hk
  cases hk with
  | inl hA => exact h1 k hA
  | inr hB => exact h2 k hB

theorem sInter_sub_left {n : Nat} (A B : SetN n) : sub (sInter A B) A := by
  intro k hk; simp [sInter] at hk; exact hk.1
theorem sInter_sub_right {n : Nat} (A B : SetN n) : sub (sInter A B) B := by
  intro k hk; simp [sInter] at hk; exact hk.2
theorem sub_sInter {n : Nat} {A B C : SetN n} (h1 : sub C A) (h2 : sub C B) :
    sub C (sInter A B) := by
  intro k hk; simp [sInter, h1 k hk, h2 k hk]

theorem sub_sInsert_self {n : Nat} (A : SetN n) (i : Fin n) : sub A (sInsert A i) := by
  intro k hk; by_cases h : k = i <;> simp [sInsert, h, hk]

theorem sInsert_self_true {n : Nat} (A : SetN n) (i : Fin n) : sInsert A i i = true := by
  simp [sInsert]

theorem sInsert_ne_true {n : Nat} (A : SetN n) {i k : Fin n} (h : k ≠ i) :
    sInsert A i k = A k := by
  simp [sInsert, h]

theorem ssub_sInsert {n : Nat} {A : SetN n} {i : Fin n} (h : A i = false) :
    ssub A (sInsert A i) := by
  refine ⟨sub_sInsert_self A i, ?_⟩
  intro heq
  have := congrFun heq i
  simp [sInsert, h] at this

theorem sInsert_sub_iff {n : Nat} {A B : SetN n} {i : Fin n} :
    sub (sInsert A i) B ↔ sub A B ∧ B i = true := by
  constructor
  · intro h
    refine ⟨sub_trans (sub_sInsert_self A i) h, h i (sInsert_self_true A i)⟩
  · intro ⟨hAB, hBi⟩ k hk
    by_cases hki : k = i
    · rw [hki]; exact hBi
    · simp [sInsert, hki] at hk; exact hAB k hk

theorem sub_sInsert_of_false {n : Nat} {A B : SetN n} {i : Fin n}
    (h : sub A (sInsert B i)) (hf : A i = false) : sub A B := by
  intro k hk
  have hki : k ≠ i := fun heq => by rw [heq, hf] at hk; cases hk
  have := h k hk
  simp [sInsert, hki] at this
  exact this

theorem sErase_self_false {n : Nat} (A : SetN n) (i : Fin n) : sErase A i i = false := by
  simp [sErase]

theorem sErase_ne {n : Nat} (A : SetN n) {i k : Fin n} (h : k ≠ i) :
    sErase A i k = A k := by
  simp [sErase, h]

theorem sErase_sub_self {n : Nat} (A : SetN n) (i : Fin n) : sub (sErase A i) A := by
  intro k hk; by_cases h : k = i <;> simp [sErase, h] at hk ⊢; exact hk

theorem ssub_sErase {n : Nat} {A : SetN n} {i : Fin n} (h : A i = true) :
    ssub (sErase A i) A := by
  refine ⟨sErase_sub_self A i, ?_⟩
  intro heq
  have := congrFun heq i
  simp [sErase, h] at this

theorem sub_sErase_iff {n : Nat} {A B : SetN n} {i : Fin n} :
    sub A (sErase B i) ↔ sub A B ∧ A i = false := by
  constructor
  · intro h
    refine ⟨sub_trans h (sErase_sub_self B i), ?_⟩
    cases hAi : A i
    · rfl
    · have := h i hAi; simp [sErase] at this
  · intro ⟨hAB, hAi⟩ k hk
    have hki : k ≠ i := fun heq => by rw [heq, hAi] at hk; cases hk
    simp [sErase, hki, hAB k hk]

theorem sErase_sub_of_true {n : Nat} {A B : SetN n} {i : Fin n}
    (h : sub (sErase A i) B) (ht : B i = true) : sub A B := by
  intro k hk
  by_cases hki : k = i
  · rw [hki]; exact ht
  · exact h k (by simp [sErase, hki, hk])

theorem sInsert_erase {n : Nat} {A : SetN n} {i : Fin n} (h : A i = true) :
    sInsert (sErase A i) i = A := by
  apply sExt; intro k
  by_cases hk : k = i <;> simp [sInsert, sErase, hk, h]

theorem inc_sInsert_of_ssub_false {n : Nat} {M X : SetN n} {i : Fin n}
    (hMX : ssub M X) (hXi : X i = false) : inc (sInsert M i) X := by
  constructor
  · intro h; have := (sInsert_sub_iff.mp h).2; rw [hXi] at this; cases this
  · intro h; exact hMX.2 (sub_antisymm hMX.1 (sub_sInsert_of_false h hXi))

theorem inc_sErase_of_ssub_true {n : Nat} {A T : SetN n} {i : Fin n}
    (hTA : ssub T A) (hTi : T i = true) : inc (sErase A i) T := by
  constructor
  · intro h
    have := sErase_sub_of_true h hTi
    exact hTA.2 (sub_antisymm hTA.1 this)
  · intro h
    have := (sub_sErase_iff.mp h).2
    rw [hTi] at this; cases this

theorem sub_between_sInsert_eq {n : Nat} {M X : SetN n} {i : Fin n}
    (h1 : sub M X) (h2 : sub X (sInsert M i)) : X = M ∨ X = sInsert M i := by
  cases hXi : X i
  · exact Or.inl (sub_antisymm (sub_sInsert_of_false h2 hXi) h1)
  · exact Or.inr (sub_antisymm h2 (sInsert_sub_iff.mpr ⟨h1, hXi⟩))

theorem sub_between_sErase_eq {n : Nat} {A X : SetN n} {i : Fin n}
    (h1 : sub (sErase A i) X) (h2 : sub X A) : X = sErase A i ∨ X = A := by
  cases hXi : X i
  · exact Or.inl (sub_antisymm (sub_sErase_iff.mpr ⟨h2, hXi⟩) h1)
  · exact Or.inr (sub_antisymm h2 (sErase_sub_of_true h1 hXi))

theorem sEmpty_ne_sFull {n : Nat} (hn : 1 ≤ n) : sEmpty n ≠ sFull n := by
  intro heq
  have h := congrFun heq ⟨0, hn⟩
  cases h

theorem sSingle_true {n : Nat} (i : Fin n) : sSingle i i = true := by
  simp [sSingle]

theorem sSingle_false {n : Nat} {i k : Fin n} (h : k ≠ i) : sSingle i k = false := by
  simp [sSingle, h]

theorem sSingle_ne_empty {n : Nat} (i : Fin n) : sSingle i ≠ sEmpty n :=
  ne_empty_of_true (sSingle_true i)

theorem sSingle_ne_full {n : Nat} (hn : 2 ≤ n) (i : Fin n) : sSingle i ≠ sFull n := by
  by_cases h0 : i.val = 0
  · apply ne_full_of_false (i := ⟨1, hn⟩)
    apply sSingle_false
    intro heq
    have hv : (1 : Nat) = i.val := congrArg Fin.val heq
    omega
  · apply ne_full_of_false (i := ⟨0, by omega⟩)
    apply sSingle_false
    intro heq
    have hv : (0 : Nat) = i.val := congrArg Fin.val heq
    omega

-- Cardinality on SetN n
def listCard {n : Nat} (xs : List (Fin n)) (A : SetN n) : Nat := xs.countP A
def sCard {n : Nat} (A : SetN n) : Nat := listCard (List.finRange n) A

theorem listCard_mono {n : Nat} (xs : List (Fin n)) {A B : SetN n} (h : sub A B) :
    listCard xs A ≤ listCard xs B := by
  induction xs with
  | nil => simp [listCard]
  | cons x xs ih =>
    simp only [listCard, List.countP_cons] at ih ⊢
    cases hA : A x
    · simp; omega
    · have hB := h x hA; simp [hB]; omega

theorem listCard_lt {n : Nat} (xs : List (Fin n)) {A B : SetN n}
    (h : sub A B) {k : Fin n} (hk : k ∈ xs) (hA : A k = false) (hB : B k = true) :
    listCard xs A < listCard xs B := by
  induction xs with
  | nil => cases hk
  | cons x xs ih =>
    simp only [listCard, List.countP_cons] at ih ⊢
    cases List.mem_cons.mp hk with
    | inl hkx =>
      subst hkx
      have hmono := listCard_mono xs h
      simp only [listCard] at hmono
      simp [hA, hB]; omega
    | inr hkxs =>
      have hlt := ih hkxs
      cases hAx : A x
      · simp; omega
      · have hBx := h x hAx; simp [hBx]; omega

theorem sCard_mono {n : Nat} {A B : SetN n} (h : sub A B) : sCard A ≤ sCard B :=
  listCard_mono _ h

theorem sCard_lt_of_ssub {n : Nat} {A B : SetN n} (h : ssub A B) : sCard A < sCard B := by
  obtain ⟨k, hAk, hBk⟩ := ssub_exists h
  exact listCard_lt _ h.1 (List.mem_finRange k) hAk hBk

theorem listCard_compl_add {n : Nat} (xs : List (Fin n)) (A : SetN n) :
    listCard xs (sCompl A) + listCard xs A = xs.length := by
  induction xs with
  | nil => simp [listCard]
  | cons x xs ih =>
    simp only [listCard, List.countP_cons, List.length_cons, sCompl] at ih ⊢
    by_cases hAx : A x = true
    · simp [hAx]; omega
    · have hf : A x = false := by cases h : A x <;> simp_all
      simp [hf]; omega

theorem sCard_compl_add {n : Nat} (A : SetN n) : sCard (sCompl A) + sCard A = n := by
  have := listCard_compl_add (List.finRange n) A
  simpa [sCard, List.length_finRange] using this

theorem listCard_eq_zero' {n : Nat} (xs : List (Fin n)) (A : SetN n) :
    xs.countP A = 0 → ∀ k ∈ xs, A k = false := by
  induction xs with
  | nil => intro _ _ hk; cases hk
  | cons x xs ih =>
    rw [List.countP_cons]
    intro h k hk
    cases hAx : A x
    · have h0 : xs.countP A = 0 := by
        rw [hAx] at h
        change xs.countP A + 0 = 0 at h
        exact Nat.eq_zero_of_add_eq_zero_right h
      cases List.mem_cons.mp hk with
      | inl hkx => subst hkx; exact hAx
      | inr hks => exact ih h0 k hks
    · simp [hAx] at h

theorem listCard_eq_zero {n : Nat} (xs : List (Fin n)) (A : SetN n) :
    listCard xs A = 0 → ∀ k ∈ xs, A k = false :=
  listCard_eq_zero' xs A

theorem sCard_eq_zero_imp {n : Nat} {A : SetN n} (h : sCard A = 0) : A = sEmpty n := by
  apply sExt; intro k
  exact listCard_eq_zero (List.finRange n) A h k (List.mem_finRange k)

theorem listCard_sSingle_nodup {n : Nat} (xs : List (Fin n)) (hnd : xs.Nodup) (i : Fin n) :
    xs.countP (sSingle i) = if i ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ⟨hxni, hxs⟩ := List.nodup_cons.mp hnd
    rw [List.countP_cons]
    by_cases hxi : x = i
    · subst hxi
      have hz : xs.countP (sSingle x) = 0 := by rw [ih hxs]; simp [hxni]
      simp [sSingle_true, hz]
    · have hne : sSingle i x = false := sSingle_false hxi
      have hmem : (i ∈ x :: xs) ↔ (i ∈ xs) := by simp [Ne.symm hxi]
      rw [hne, ih hxs]
      simp [hmem]

theorem sCard_sSingle {n : Nat} (i : Fin n) : sCard (sSingle i) = 1 := by
  unfold sCard listCard
  rw [listCard_sSingle_nodup _ (List.nodup_finRange n) i]
  simp [List.mem_finRange i]

theorem listCard_eq_one_imp {n : Nat} (xs : List (Fin n)) (A : SetN n) :
    xs.countP A = 1 → ∃ i ∈ xs, A i = true ∧ ∀ k ∈ xs, A k = true → k = i := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons]
    intro h
    cases hAx : A x
    · simp [hAx] at h
      obtain ⟨i, hi, hAi, huniq⟩ := ih h
      refine ⟨i, List.mem_cons_of_mem x hi, hAi, ?_⟩
      intro k hk hAk
      cases List.mem_cons.mp hk with
      | inl hkx => subst hkx; rw [hAx] at hAk; cases hAk
      | inr hks => exact huniq k hks hAk
    · have h0 : xs.countP A = 0 := by
        rw [hAx] at h
        change xs.countP A + 1 = 1 at h
        omega
      refine ⟨x, List.mem_cons_self, hAx, ?_⟩
      intro k hk hAk
      cases List.mem_cons.mp hk with
      | inl hkx => exact hkx
      | inr hks =>
        have hf := listCard_eq_zero' xs A h0 k hks
        rw [hAk] at hf; cases hf

theorem sCard_eq_one_imp {n : Nat} {A : SetN n} (h : sCard A = 1) :
    ∃ i : Fin n, A = sSingle i := by
  obtain ⟨i, _, hAi, huniq⟩ := listCard_eq_one_imp (List.finRange n) A h
  refine ⟨i, sExt ?_⟩
  intro k
  cases hAk : A k
  · by_cases hki : k = i
    · subst hki; rw [hAi] at hAk; cases hAk
    · exact (sSingle_false hki).symm
  · have hki := huniq k (List.mem_finRange k) hAk
    subst hki; exact (sSingle_true k).symm

theorem listCard_insert {n : Nat} (xs : List (Fin n)) (hnd : xs.Nodup)
    {A : SetN n} {i : Fin n} (hAi : A i = false) :
    xs.countP (sInsert A i) = xs.countP A + if i ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ⟨hxni, hxs⟩ := List.nodup_cons.mp hnd
    rw [List.countP_cons, List.countP_cons]
    by_cases hxi : x = i
    · subst hxi
      have heq : xs.countP (sInsert A x) = xs.countP A := by
        rw [ih hxs]; simp [hxni]
      simp [sInsert_self_true, hAi, heq]
    · have hne : sInsert A i x = A x := sInsert_ne_true A hxi
      have hmem : (i ∈ x :: xs) ↔ (i ∈ xs) := by simp [Ne.symm hxi]
      rw [hne, ih hxs]
      simp [hmem]; omega

theorem sCard_insert {n : Nat} {A : SetN n} {i : Fin n} (hAi : A i = false) :
    sCard (sInsert A i) = sCard A + 1 := by
  unfold sCard listCard
  rw [listCard_insert _ (List.nodup_finRange n) hAi]
  simp [List.mem_finRange i]

theorem listCard_full {n : Nat} (xs : List (Fin n)) : xs.countP (sFull n) = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.countP_cons, List.length_cons, ih]; simp [sFull]

theorem sCard_full (n : Nat) : sCard (sFull n) = n := by
  unfold sCard listCard
  rw [listCard_full, List.length_finRange]

theorem sCard_empty (n : Nat) : sCard (sEmpty n) = 0 := by
  have := sCard_compl_add (sEmpty n)
  rw [sCompl_empty, sCard_full] at this; omega

-- Swap lemma: M \ {j} <= Z <= M u {i} with i in Z, j not in Z forces Z = (M \ {j}) u {i}
theorem swap_eq {n : Nat} {M Z : SetN n} {i j : Fin n}
    (hMi : M i = false) (hMj : M j = true)
    (hlo : sub (sErase M j) Z) (hhi : sub Z (sInsert M i))
    (hZi : Z i = true) (hZj : Z j = false) :
    Z = sInsert (sErase M j) i := by
  apply sExt; intro k
  by_cases hki : k = i
  · subst hki; simp [sInsert, hZi]
  · by_cases hkj : k = j
    · subst hkj; simp [sInsert, sErase, hki, hZj]
    · cases hZk : Z k
      · have : sErase M j k = false := by
          cases h : sErase M j k
          · rfl
          · have := hlo k h; rw [hZk] at this; cases this
        simp [sInsert, hki, this]
      · have h1 := hhi k hZk
        simp [sInsert, hki] at h1
        simp [sInsert, sErase, hki, hkj, h1]

theorem sCard_swap {n : Nat} {M : SetN n} {i j : Fin n}
    (hMi : M i = false) (hMj : M j = true) :
    sCard (sInsert (sErase M j) i) = sCard M := by
  have hij : i ≠ j := fun h => by rw [h, hMj] at hMi; cases hMi
  have he : sErase M j i = false := by simp [sErase, hij, hMi]
  have h1 := sCard_insert he
  have h2 := sCard_insert (A := sErase M j) (i := j) (sErase_self_false M j)
  rw [sInsert_erase hMj] at h2
  omega

-- ============================================================================
-- Section 2: The 4-element poset N, saturation, and duality
-- ============================================================================

/-- `isN a b c d` means `{a, b, c, d}` is an induced copy of N:
    minimal elements `a, b`; maximal elements `c, d`;
    strict inclusions `a ⊂ c`, `b ⊂ c`, `b ⊂ d`;
    all other pairs incomparable (`a ⊥ b`, `a ⊥ d`, `c ⊥ d`). -/
def isN {n : Nat} (a b c d : SetN n) : Prop :=
  ssub a c ∧ ssub b c ∧ ssub b d ∧ inc a b ∧ inc a d ∧ inc c d

/-- Explicit order relation of the abstract 4-point poset N on `Fin 4`:
    `0 < 2`, `1 < 2`, `1 < 3`, plus reflexive pairs. -/
def NRel (x y : Fin 4) : Prop :=
  x = y ∨ (x.val = 0 ∧ y.val = 2) ∨ (x.val = 1 ∧ y.val = 2) ∨ (x.val = 1 ∧ y.val = 3)

/-- Non-vacuity / faithfulness check: `isN a b c d` gives an exact injective
    order-embedding of `(Fin 4, NRel)` into `(SetN n, sub)`. -/
theorem isN_gives_embedding {n : Nat} {a b c d : SetN n} (h : isN a b c d) :
    ∃ f : Fin 4 → SetN n,
      (∀ x y, f x = f y → x = y) ∧
      (∀ x y, NRel x y ↔ sub (f x) (f y)) := by
  let f : Fin 4 → SetN n := fun x =>
    match x.val with
    | 0 => a
    | 1 => b
    | 2 => c
    | _ => d
  have hiff : ∀ x y : Fin 4, NRel x y ↔ sub (f x) (f y) := by
    intro x y
    rcases h with ⟨hac, hbc, hbd, hab, had, hcd⟩
    have hx := x.isLt; have hy := y.isLt
    match x, y with
    | ⟨0, _⟩, ⟨0, _⟩ => simp [NRel, f, sub_refl]
    | ⟨0, _⟩, ⟨1, _⟩ => simp [NRel, f, hab.1]
    | ⟨0, _⟩, ⟨2, _⟩ => simp [NRel, f, hac.1]
    | ⟨0, _⟩, ⟨3, _⟩ => simp [NRel, f, had.1]
    | ⟨1, _⟩, ⟨0, _⟩ => simp [NRel, f, hab.2]
    | ⟨1, _⟩, ⟨1, _⟩ => simp [NRel, f, sub_refl]
    | ⟨1, _⟩, ⟨2, _⟩ => simp [NRel, f, hbc.1]
    | ⟨1, _⟩, ⟨3, _⟩ => simp [NRel, f, hbd.1]
    | ⟨2, _⟩, ⟨0, _⟩ =>
      constructor
      · intro hr; simp [NRel] at hr
      · intro hs; exact False.elim (hac.2 (sub_antisymm hac.1 hs))
    | ⟨2, _⟩, ⟨1, _⟩ =>
      constructor
      · intro hr; simp [NRel] at hr
      · intro hs; exact False.elim (hbc.2 (sub_antisymm hbc.1 hs))
    | ⟨2, _⟩, ⟨2, _⟩ => simp [NRel, f, sub_refl]
    | ⟨2, _⟩, ⟨3, _⟩ => simp [NRel, f, hcd.1]
    | ⟨3, _⟩, ⟨0, _⟩ => simp [NRel, f, had.2]
    | ⟨3, _⟩, ⟨1, _⟩ =>
      constructor
      · intro hr; simp [NRel] at hr
      · intro hs; exact False.elim (hbd.2 (sub_antisymm hbd.1 hs))
    | ⟨3, _⟩, ⟨2, _⟩ => simp [NRel, f, hcd.2]
    | ⟨3, _⟩, ⟨3, _⟩ => simp [NRel, f, sub_refl]
  refine ⟨f, ?_, hiff⟩
  intro x y heq
  have h1 : NRel x y := (hiff x y).mpr (heq ▸ sub_refl (f x))
  have h2 : NRel y x := (hiff y x).mpr (heq ▸ sub_refl (f x))
  rcases h1 with rfl | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rfl
  · rcases h2 with rfl | ⟨hy', _⟩ | ⟨hy', _⟩ | ⟨hy', _⟩ <;> omega
  · rcases h2 with rfl | ⟨hy', _⟩ | ⟨hy', _⟩ | ⟨hy', _⟩ <;> omega
  · rcases h2 with rfl | ⟨hy', _⟩ | ⟨hy', _⟩ | ⟨hy', _⟩ <;> omega

theorem isN_sCompl_iff {n : Nat} {a b c d : SetN n} :
    isN (sCompl d) (sCompl c) (sCompl b) (sCompl a) ↔ isN a b c d := by
  simp only [isN, ssub_sCompl_iff, inc_sCompl_iff]
  constructor
  · intro ⟨hbd, hbc, hac, hcd, had, hab⟩
    exact ⟨hac, hbc, hbd, hab, had, hcd⟩
  · intro ⟨hac, hbc, hbd, hab, had, hcd⟩
    exact ⟨hbd, hbc, hac, hcd, had, hab⟩

theorem isN_sCompl {n : Nat} {a b c d : SetN n} (h : isN a b c d) :
    isN (sCompl d) (sCompl c) (sCompl b) (sCompl a) :=
  isN_sCompl_iff.mpr h

theorem isN_no_empty {n : Nat} {a b c d : SetN n} (h : isN a b c d) :
    a ≠ sEmpty n ∧ b ≠ sEmpty n ∧ c ≠ sEmpty n ∧ d ≠ sEmpty n :=
  ⟨ne_empty_of_inc h.2.2.2.1, ne_empty_of_inc (inc_symm h.2.2.2.1),
   ne_empty_of_inc h.2.2.2.2.2, ne_empty_of_inc (inc_symm h.2.2.2.2.2)⟩

theorem isN_no_full {n : Nat} {a b c d : SetN n} (h : isN a b c d) :
    a ≠ sFull n ∧ b ≠ sFull n ∧ c ≠ sFull n ∧ d ≠ sFull n :=
  ⟨ne_full_of_inc h.2.2.2.1, ne_full_of_inc (inc_symm h.2.2.2.1),
   ne_full_of_inc h.2.2.2.2.2, ne_full_of_inc (inc_symm h.2.2.2.2.2)⟩

def hasN {n : Nat} (F : List (SetN n)) : Prop :=
  ∃ a b c d, a ∈ F ∧ b ∈ F ∧ c ∈ F ∧ d ∈ F ∧ isN a b c d

def isNFree {n : Nat} (F : List (SetN n)) : Prop := ¬ hasN F

def isNSaturated {n : Nat} (F : List (SetN n)) : Prop :=
  F.Nodup ∧ isNFree F ∧ ∀ X : SetN n, X ∉ F → hasN (X :: F)

theorem not_isN_of_free {n : Nat} {F : List (SetN n)} (hf : isNFree F)
    {a b c d : SetN n} (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) (hd : d ∈ F) :
    ¬ isN a b c d :=
  fun h => hf ⟨a, b, c, d, ha, hb, hc, hd, h⟩

theorem hasN_map_sCompl_iff {n : Nat} (F : List (SetN n)) :
    hasN (F.map sCompl) ↔ hasN F := by
  constructor
  · intro ⟨a, b, c, d, ha, hb, hc, hd, hn⟩
    obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
    exact ⟨d', c', b', a', hd', hc', hb', ha', isN_sCompl_iff.mp hn⟩
  · intro ⟨a, b, c, d, ha, hb, hc, hd, hn⟩
    exact ⟨sCompl d, sCompl c, sCompl b, sCompl a,
      List.mem_map_of_mem hd, List.mem_map_of_mem hc,
      List.mem_map_of_mem hb, List.mem_map_of_mem ha, isN_sCompl hn⟩

theorem isNSaturated_map_sCompl {n : Nat} {F : List (SetN n)} (hs : isNSaturated F) :
    isNSaturated (F.map sCompl) := by
  refine ⟨?_, ?_, ?_⟩
  · exact nodup_map_inj (fun _ _ h => sCompl_inj h) hs.1
  · intro h; exact hs.2.1 ((hasN_map_sCompl_iff F).mp h)
  · intro X hX
    have hXn : sCompl X ∉ F := by
      intro hm
      exact hX (by simpa [sCompl_invol] using List.mem_map_of_mem (f := sCompl) hm)
    have hh := hs.2.2 (sCompl X) hXn
    have hm : hasN ((sCompl X :: F).map sCompl) := (hasN_map_sCompl_iff _).mpr hh
    simpa [List.map_cons, sCompl_invol] using hm

-- Roles of X in an induced N of X :: F
def isMin1N {n : Nat} (F : List (SetN n)) (X : SetN n) : Prop :=
  ∃ b c d, b ∈ F ∧ c ∈ F ∧ d ∈ F ∧ isN X b c d
def isMin2N {n : Nat} (F : List (SetN n)) (X : SetN n) : Prop :=
  ∃ a c d, a ∈ F ∧ c ∈ F ∧ d ∈ F ∧ isN a X c d
def isMax1N {n : Nat} (F : List (SetN n)) (X : SetN n) : Prop :=
  ∃ a b d, a ∈ F ∧ b ∈ F ∧ d ∈ F ∧ isN a b X d
def isMax2N {n : Nat} (F : List (SetN n)) (X : SetN n) : Prop :=
  ∃ a b c, a ∈ F ∧ b ∈ F ∧ c ∈ F ∧ isN a b c X

def isMinN {n : Nat} (F : List (SetN n)) (X : SetN n) : Prop := isMin1N F X ∨ isMin2N F X
def isMaxN {n : Nat} (F : List (SetN n)) (X : SetN n) : Prop := isMax1N F X ∨ isMax2N F X

theorem sat_gives_role {n : Nat} {F : List (SetN n)} (hs : isNSaturated F)
    {X : SetN n} (hX : X ∉ F) : isMinN F X ∨ isMaxN F X := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hn⟩ := hs.2.2 X hX
  have h1 := List.mem_cons.mp ha
  have h2 := List.mem_cons.mp hb
  have h3 := List.mem_cons.mp hc
  have h4 := List.mem_cons.mp hd
  rcases h1 with rfl | ha'
  · rcases h2 with heq | hb'
    · exact False.elim (inc_ne hn.2.2.2.1 heq.symm)
    · rcases h3 with heq | hc'
      · exact False.elim (ssub_ne hn.1 heq.symm)
      · rcases h4 with heq | hd'
        · exact False.elim (inc_ne hn.2.2.2.2.1 heq.symm)
        · exact Or.inl (Or.inl ⟨b, c, d, hb', hc', hd', hn⟩)
  · rcases h2 with rfl | hb'
    · rcases h3 with heq | hc'
      · exact False.elim (ssub_ne hn.2.1 heq.symm)
      · rcases h4 with heq | hd'
        · exact False.elim (ssub_ne hn.2.2.1 heq.symm)
        · exact Or.inl (Or.inr ⟨a, c, d, ha', hc', hd', hn⟩)
    · rcases h3 with rfl | hc'
      · rcases h4 with heq | hd'
        · exact False.elim (inc_ne hn.2.2.2.2.2 heq.symm)
        · exact Or.inr (Or.inl ⟨a, b, d, ha', hb', hd', hn⟩)
      · rcases h4 with rfl | hd'
        · exact Or.inr (Or.inr ⟨a, b, c, ha', hb', hc', hn⟩)
        · exact False.elim (hs.2.1 ⟨a, b, c, d, ha', hb', hc', hd', hn⟩)

theorem empty_mem_of_sat {n : Nat} {F : List (SetN n)} (hs : isNSaturated F) :
    sEmpty n ∈ F := by
  by_cases h : sEmpty n ∈ F
  · exact h
  · exfalso
    rcases sat_gives_role hs h with (⟨_, _, _, _, _, _, hn⟩ | ⟨_, _, _, _, _, _, hn⟩) |
                                    (⟨_, _, _, _, _, _, hn⟩ | ⟨_, _, _, _, _, _, hn⟩)
    · exact (isN_no_empty hn).1 rfl
    · exact (isN_no_empty hn).2.1 rfl
    · exact (isN_no_empty hn).2.2.1 rfl
    · exact (isN_no_empty hn).2.2.2 rfl

theorem full_mem_of_sat {n : Nat} {F : List (SetN n)} (hs : isNSaturated F) :
    sFull n ∈ F := by
  by_cases h : sFull n ∈ F
  · exact h
  · exfalso
    rcases sat_gives_role hs h with (⟨_, _, _, _, _, _, hn⟩ | ⟨_, _, _, _, _, _, hn⟩) |
                                    (⟨_, _, _, _, _, _, hn⟩ | ⟨_, _, _, _, _, _, hn⟩)
    · exact (isN_no_full hn).1 rfl
    · exact (isN_no_full hn).2.1 rfl
    · exact (isN_no_full hn).2.2.1 rfl
    · exact (isN_no_full hn).2.2.2 rfl

-- Helper: list union and list intersection
def listUnion {n : Nat} : List (SetN n) → SetN n
  | [] => sEmpty n
  | B :: Bs => sUnion B (listUnion Bs)

def listInter {n : Nat} : List (SetN n) → SetN n
  | [] => sFull n
  | A :: As => sInter A (listInter As)

theorem sub_listUnion_of_mem {n : Nat} {Bs : List (SetN n)} {B : SetN n} (h : B ∈ Bs) :
    sub B (listUnion Bs) := by
  induction Bs with
  | nil => cases h
  | cons X Xs ih =>
    cases List.mem_cons.mp h with
    | inl heq => subst heq; exact sub_sUnion_left B (listUnion Xs)
    | inr hmem => exact sub_trans (ih hmem) (sub_sUnion_right X (listUnion Xs))

theorem listUnion_sub {n : Nat} {Bs : List (SetN n)} {C : SetN n}
    (h : ∀ B ∈ Bs, sub B C) : sub (listUnion Bs) C := by
  induction Bs with
  | nil => exact sub_empty C
  | cons X Xs ih =>
    exact sUnion_sub (h X List.mem_cons_self) (ih (fun B hB => h B (List.mem_cons_of_mem X hB)))

theorem listUnion_not_sub_exists {n : Nat} {Bs : List (SetN n)} {C : SetN n}
    (h : ¬ sub (listUnion Bs) C) : ∃ B ∈ Bs, ¬ sub B C := by
  by_cases hex : ∃ B ∈ Bs, ¬ sub B C
  · exact hex
  · exfalso
    apply h
    apply listUnion_sub
    intro B hB
    by_cases hs : sub B C
    · exact hs
    · exact False.elim (hex ⟨B, hB, hs⟩)

theorem listInter_sub_of_mem {n : Nat} {As : List (SetN n)} {A : SetN n} (h : A ∈ As) :
    sub (listInter As) A := by
  induction As with
  | nil => cases h
  | cons X Xs ih =>
    cases List.mem_cons.mp h with
    | inl heq => subst heq; exact sInter_sub_left A (listInter Xs)
    | inr hmem => exact sub_trans (sInter_sub_right X (listInter Xs)) (ih hmem)

theorem sub_listInter {n : Nat} {As : List (SetN n)} {C : SetN n}
    (h : ∀ A ∈ As, sub C A) : sub C (listInter As) := by
  induction As with
  | nil => exact sub_full C
  | cons X Xs ih =>
    exact sub_sInter (h X List.mem_cons_self) (ih (fun A hA => h A (List.mem_cons_of_mem X hA)))

theorem sCompl_listUnion {n : Nat} (Bs : List (SetN n)) :
    sCompl (listUnion Bs) = listInter (Bs.map sCompl) := by
  induction Bs with
  | nil => rfl
  | cons X Xs ih =>
    apply sExt; intro k
    have hk : Bool.not (listUnion Xs k) = listInter (Xs.map sCompl) k := congrFun ih k
    change Bool.not (X k || listUnion Xs k) = (Bool.not (X k) && listInter (Xs.map sCompl) k)
    rw [← hk]; cases X k <;> cases listUnion Xs k <;> rfl

theorem sCompl_listInter {n : Nat} (As : List (SetN n)) :
    sCompl (listInter As) = listUnion (As.map sCompl) := by
  induction As with
  | nil => rfl
  | cons X Xs ih =>
    apply sExt; intro k
    have hk : Bool.not (listInter Xs k) = listUnion (Xs.map sCompl) k := congrFun ih k
    change Bool.not (X k && listInter Xs k) = (Bool.not (X k) || listUnion (Xs.map sCompl) k)
    rw [← hk]; cases X k <;> cases listInter Xs k <;> rfl

-- ============================================================================
-- Section 3: Lemma 2 (unions/intersections) and Lemma 3 (butterfly midpoints)
-- ============================================================================

theorem union_not_minN {n : Nat} {F Bs : List (SetN n)}
    (hs : isNSaturated F) (hsub : ∀ B ∈ Bs, B ∈ F) (_hU : listUnion Bs ∉ F) :
    ¬ isMinN F (listUnion Bs) := by
  intro hm
  have hfree := hs.2.1
  rcases hm with ⟨b, c, d, hb, hc, hd, hUc, hbc, hbd, hUb, hUd, hcd⟩ |
                 ⟨a, c, d, ha, hc, hd, hac, haU, hUd, hU_a, had, hcd⟩
  · -- Case (ii): U = listUnion Bs is min1, comparable only to c
    obtain ⟨B, hBBs, hBd⟩ := listUnion_not_sub_exists hUd.1
    have hBF := hsub B hBBs
    have hBsubU : sub B (listUnion Bs) := sub_listUnion_of_mem hBBs
    have hBc : ssub B c := ssub_of_sub_of_ssub hBsubU hUc
    have hdB : ¬ sub d B := fun h => hUd.2 (sub_trans h hBsubU)
    have hBc' : ¬ sub B b := fun h => hBd (sub_trans h hbd.1)
    have hbB : ¬ sub b B := fun h => hUb.2 (sub_trans h hBsubU)
    exact not_isN_of_free hfree hBF hb hc hd
      ⟨hBc, hbc, hbd, ⟨hBc', hbB⟩, ⟨hBd, hdB⟩, hcd⟩
  · -- Case (i): U = listUnion Bs is min2, comparable to both c and d
    obtain ⟨B, hBBs, hBa⟩ := listUnion_not_sub_exists hU_a.2
    have hBF := hsub B hBBs
    have hBsubU : sub B (listUnion Bs) := sub_listUnion_of_mem hBBs
    have hBc : ssub B c := ssub_of_sub_of_ssub hBsubU haU
    have hBd : ssub B d := ssub_of_sub_of_ssub hBsubU hUd
    have haB : ¬ sub a B := fun h => hU_a.1 (sub_trans h hBsubU)
    exact not_isN_of_free hfree ha hBF hc hd
      ⟨hac, hBc, hBd, ⟨haB, hBa⟩, had, hcd⟩

theorem union_gives_max1N {n : Nat} {F Bs : List (SetN n)}
    (hs : isNSaturated F) (hsub : ∀ B ∈ Bs, B ∈ F) (hU : listUnion Bs ∉ F) :
    isMax1N F (listUnion Bs) := by
  have hmax : isMaxN F (listUnion Bs) := by
    rcases sat_gives_role hs hU with hmin | hmax
    · exact False.elim (union_not_minN hs hsub hU hmin)
    · exact hmax
  rcases hmax with h1 | ⟨a, b, c, ha, hb, hc, hac, hbc, hbU, hab, haU, hcU⟩
  · exact h1
  · -- Case (iii): U is max2, comparable only to b; replace a by some B in Bs
    obtain ⟨B, hBBs, hBc⟩ := listUnion_not_sub_exists hcU.2
    have hBF := hsub B hBBs
    have hBsubU : sub B (listUnion Bs) := sub_listUnion_of_mem hBBs
    have hBU : ssub B (listUnion Bs) := ⟨hBsubU, fun heq => hU (heq ▸ hBF)⟩
    have hcB : ¬ sub c B := fun h => hcU.1 (sub_trans h hBsubU)
    have hBa : ¬ sub B a := fun h => hBc (sub_trans h hac.1)
    have haB : ¬ sub a B := fun h => haU.1 (sub_trans h hBsubU)
    have hBb : ¬ sub B b := fun h => hBc (sub_trans h hbc.1)
    have hbB : ¬ sub b B := by
      intro h
      have hss : ssub b B := ⟨h, fun heq => hBc (heq ▸ hbc.1)⟩
      exact not_isN_of_free hs.2.1 ha hb hc hBF
        ⟨hac, hbc, hss, hab, ⟨haB, hBa⟩, ⟨hcB, hBc⟩⟩
    exact ⟨B, b, c, hBF, hb, hc, hBU, hbU, hbc, ⟨hBb, hbB⟩, ⟨hBc, hcB⟩, inc_symm hcU⟩

theorem inter_not_maxN {n : Nat} {F As : List (SetN n)}
    (hs : isNSaturated F) (hsub : ∀ A ∈ As, A ∈ F) (hI : listInter As ∉ F) :
    ¬ isMaxN F (listInter As) := by
  intro hm
  have hs' := isNSaturated_map_sCompl hs
  have hsub' : ∀ B ∈ As.map sCompl, B ∈ F.map sCompl := by
    intro B hB
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
    exact List.mem_map_of_mem (hsub A hA)
  have hU' : listUnion (As.map sCompl) ∉ F.map sCompl := by
    rw [← sCompl_listInter]
    intro hmem
    obtain ⟨X, hX, heq⟩ := List.mem_map.mp hmem
    exact hI (sCompl_inj heq ▸ hX)
  apply union_not_minN hs' hsub' hU'
  rw [← sCompl_listInter]
  rcases hm with ⟨a, b, d, ha, hb, hd, hn⟩ | ⟨a, b, c, ha, hb, hc, hn⟩
  · exact Or.inr ⟨sCompl d, sCompl b, sCompl a,
      List.mem_map_of_mem hd, List.mem_map_of_mem hb, List.mem_map_of_mem ha,
      isN_sCompl hn⟩
  · exact Or.inl ⟨sCompl c, sCompl b, sCompl a,
      List.mem_map_of_mem hc, List.mem_map_of_mem hb, List.mem_map_of_mem ha,
      isN_sCompl hn⟩

theorem inter_gives_min2N {n : Nat} {F As : List (SetN n)}
    (hs : isNSaturated F) (hsub : ∀ A ∈ As, A ∈ F) (hI : listInter As ∉ F) :
    isMin2N F (listInter As) := by
  have hs' := isNSaturated_map_sCompl hs
  have hsub' : ∀ B ∈ As.map sCompl, B ∈ F.map sCompl := by
    intro B hB
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
    exact List.mem_map_of_mem (hsub A hA)
  have hU' : listUnion (As.map sCompl) ∉ F.map sCompl := by
    rw [← sCompl_listInter]
    intro hmem
    obtain ⟨X, hX, heq⟩ := List.mem_map.mp hmem
    exact hI (sCompl_inj heq ▸ hX)
  obtain ⟨a', b', d', ha', hb', hd', hn⟩ := union_gives_max1N hs' hsub' hU'
  rw [← sCompl_listInter] at hn
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hd'
  exact ⟨d, b, a, hd, hb, ha, isN_sCompl_iff.mp hn⟩

-- Lemma 3: Every two-sided family configuration has a midpoint in F
theorem midpoint_aux {n : Nat} {F : List (SetN n)} (hs : isNSaturated F) :
    ∀ k : Nat, ∀ As Bs : List (SetN n),
      As ≠ [] → Bs ≠ [] →
      (∀ A ∈ As, A ∈ F) → (∀ B ∈ Bs, B ∈ F) →
      sub (listUnion Bs) (listInter As) →
      sCard (listInter As) - sCard (listUnion Bs) ≤ k →
      ∃ M ∈ F, sub (listUnion Bs) M ∧ sub M (listInter As) := by
  intro k
  induction k with
  | zero =>
    intro As Bs hAne hBne hAF hBF hsub hk
    have hUsubI := hsub
    by_cases hUF : listUnion Bs ∈ F
    · exact ⟨listUnion Bs, hUF, sub_refl _, hsub⟩
    · by_cases hIF : listInter As ∈ F
      · exact ⟨listInter As, hIF, hsub, sub_refl _⟩
      · have hcard : sCard (listUnion Bs) = sCard (listInter As) := by
          have := sCard_mono hUsubI; omega
        have heq : listUnion Bs = listInter As := by
          rcases eq_or_ssub_of_sub hUsubI with heq | hss
          · exact heq
          · have := sCard_lt_of_ssub hss; omega
        exfalso
        have hmin := inter_gives_min2N hs hAF hIF
        rw [← heq] at hmin
        exact union_not_minN hs hBF hUF (Or.inr hmin)
  | succ k ih =>
    intro As Bs hAne hBne hAF hBF hsub hk
    by_cases hUF : listUnion Bs ∈ F
    · exact ⟨listUnion Bs, hUF, sub_refl _, hsub⟩
    · by_cases hIF : listInter As ∈ F
      · exact ⟨listInter As, hIF, hsub, sub_refl _⟩
      · have hUI : ssub (listUnion Bs) (listInter As) := by
          rcases eq_or_ssub_of_sub hsub with heq | hss
          · exfalso
            have hmin := inter_gives_min2N hs hAF hIF
            rw [← heq] at hmin
            exact union_not_minN hs hBF hUF (Or.inr hmin)
          · exact hss
        obtain ⟨Z, X, Y, hZF, hXF, hYF, hZI, hIX, hIY, hIZ, hZY, hXY⟩ :=
          inter_gives_min2N hs hAF hIF
        obtain ⟨X', Y', Z', hX'F, hY'F, hZ'F, hX'U, hY'U, hY'Z', hX'Y', hX'Z', hUZ'⟩ :=
          union_gives_max1N hs hBF hUF
        -- Note: isN a b c d = ssub a c ∧ ssub b c ∧ ssub b d ∧ inc a b ∧ inc a d ∧ inc c d
        -- In min2N: isN Z (listInter As) X Y => Z ⊂ X, I ⊂ X, I ⊂ Y, Z ⊥ I, Z ⊥ Y, X ⊥ Y
        -- In max1N: isN X' Y' (listUnion Bs) Z' => X' ⊂ U, Y' ⊂ U, Y' ⊂ Z', X' ⊥ Y', X' ⊥ Z', U ⊥ Z'
        -- Deduce Z' ⊂ I
        have hZ'I : ssub Z' (listInter As) := by
          rcases trichotomy Z' (listInter As) with heq | hlt | hgt | hinc
          · exact False.elim (hIF (heq ▸ hZ'F))
          · exact hlt
          · exact False.elim (hUZ'.1 (sub_trans hUI.1 hgt.1))
          · exfalso
            apply inter_not_maxN hs hAF hIF
            refine Or.inl ⟨X', Y', Z', hX'F, hY'F, hZ'F, ?_⟩
            exact ⟨ssub_of_ssub_of_sub hX'U hUI.1, ssub_of_ssub_of_sub hY'U hUI.1,
                   hY'Z', hX'Y', hX'Z', inc_symm hinc⟩
        -- Deduce U ⊂ Z
        have hUZ : ssub (listUnion Bs) Z := by
          rcases trichotomy (listUnion Bs) Z with heq | hlt | hgt | hinc
          · exact False.elim (hUF (heq.symm ▸ hZF))
          · exact hlt
          · exact False.elim (hIZ.1 (sub_trans hgt.1 hUI.1))
          · exfalso
            apply union_not_minN hs hBF hUF
            refine Or.inr ⟨Z, X, Y, hZF, hXF, hYF, ?_⟩
            exact ⟨hZI, ssub_of_sub_of_ssub hUI.1 hIX, ssub_of_sub_of_ssub hUI.1 hIY,
                   inc_symm hinc, hZY, hXY⟩
        -- Deduce Z' ⊂ Z
        have hZ'Z : ssub Z' Z := by
          rcases trichotomy Z' Z with heq | hlt | hgt | hinc
          · exfalso
            subst heq
            exact not_isN_of_free hs.2.1 hZ'F hX'F hXF hYF
              ⟨ssub_of_ssub_of_sub hZ'I hIX.1,
               ssub_trans hX'U (ssub_of_ssub_of_sub hUI hIX.1),
               ssub_trans hX'U (ssub_of_ssub_of_sub hUI hIY.1),
               inc_symm hX'Z', hZY, hXY⟩
          · exact hlt
          · exact False.elim (hIZ.1 (sub_trans hgt.1 hZ'I.1))
          · exfalso
            exact not_isN_of_free hs.2.1 hZF hZ'F hXF hYF
              ⟨hZI, ssub_of_ssub_of_sub hZ'I hIX.1, ssub_of_ssub_of_sub hZ'I hIY.1,
               inc_symm hinc, hZY, hXY⟩
        -- Wait: fix the eq branch cleanly: isN Z' X' X Y has Z' ⊂ X, X' ⊂ X, X' ⊂ Y, Z' ⊥ X', Z' ⊥ Y, X ⊥ Y!
        -- Recurse on (Z :: As) and (Z' :: Bs)
        have hsub2 : sub (listUnion (Z' :: Bs)) (listInter (Z :: As)) := by
          simp only [listUnion, listInter]
          exact sUnion_sub (sub_sInter hZ'Z.1 hZ'I.1) (sub_sInter hUZ.1 hUI.1)
        have hlt_U : sCard (listUnion Bs) < sCard (listUnion (Z' :: Bs)) := by
          apply sCard_lt_of_ssub
          refine ⟨sub_sUnion_right Z' (listUnion Bs), ?_⟩
          intro heq
          exact hUZ'.2 (heq ▸ sub_sUnion_left Z' (listUnion Bs))
        have hlt_I : sCard (listInter (Z :: As)) < sCard (listInter As) := by
          apply sCard_lt_of_ssub
          refine ⟨sInter_sub_right Z (listInter As), ?_⟩
          intro heq
          exact hIZ.2 (heq.symm ▸ sInter_sub_left Z (listInter As))
        have hk2 : sCard (listInter (Z :: As)) - sCard (listUnion (Z' :: Bs)) ≤ k := by omega
        have hAF2 : ∀ A ∈ Z :: As, A ∈ F := fun A hA => by
          cases List.mem_cons.mp hA with
          | inl heq => exact heq ▸ hZF
          | inr hm => exact hAF A hm
        have hBF2 : ∀ B ∈ Z' :: Bs, B ∈ F := fun B hB => by
          cases List.mem_cons.mp hB with
          | inl heq => exact heq ▸ hZ'F
          | inr hm => exact hBF B hm
        obtain ⟨M, hMF, hBM, hMA⟩ :=
          ih (Z :: As) (Z' :: Bs) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hAF2 hBF2 hsub2 hk2
        exact ⟨M, hMF,
          sub_trans (sub_sUnion_right Z' (listUnion Bs)) hBM,
          sub_trans hMA (sInter_sub_right Z (listInter As))⟩

theorem midpoint_exists {n : Nat} {F As Bs : List (SetN n)} (hs : isNSaturated F)
    (hAne : As ≠ []) (hBne : Bs ≠ [])
    (hAF : ∀ A ∈ As, A ∈ F) (hBF : ∀ B ∈ Bs, B ∈ F)
    (hsub : sub (listUnion Bs) (listInter As)) :
    ∃ M ∈ F, sub (listUnion Bs) M ∧ sub M (listInter As) :=
  midpoint_aux hs _ As Bs hAne hBne hAF hBF hsub (Nat.le_refl _)

theorem butterfly_midpoint {n : Nat} {F : List (SetN n)} (hs : isNSaturated F)
    {B1 B2 A1 A2 : SetN n}
    (hB1 : B1 ∈ F) (hB2 : B2 ∈ F) (hA1 : A1 ∈ F) (hA2 : A2 ∈ F)
    (h11 : sub B1 A1) (h12 : sub B1 A2) (h21 : sub B2 A1) (h22 : sub B2 A2) :
    ∃ M ∈ F, sub B1 M ∧ sub B2 M ∧ sub M A1 ∧ sub M A2 := by
  have hsub : sub (listUnion [B1, B2]) (listInter [A1, A2]) := by
    apply listUnion_sub
    intro B hB
    apply sub_listInter
    intro A hA
    rcases List.mem_cons.mp hB with rfl | hB'
    · rcases List.mem_cons.mp hA with rfl | hA'
      · exact h11
      · rcases List.mem_cons.mp hA' with rfl | hA''
        · exact h12
        · cases hA''
    · rcases List.mem_cons.mp hB' with rfl | hB''
      · rcases List.mem_cons.mp hA with rfl | hA'
        · exact h21
        · rcases List.mem_cons.mp hA' with rfl | hA''
          · exact h22
          · cases hA''
      · cases hB''
  have hAF : ∀ A ∈ [A1, A2], A ∈ F := by
    intro A hA; rcases List.mem_cons.mp hA with rfl | h'
    · exact hA1
    · rcases List.mem_cons.mp h' with rfl | h''; exact hA2; cases h''
  have hBF : ∀ B ∈ [B1, B2], B ∈ F := by
    intro B hB; rcases List.mem_cons.mp hB with rfl | h'
    · exact hB1
    · rcases List.mem_cons.mp h' with rfl | h''; exact hB2; cases h''
  obtain ⟨M, hMF, hBM, hMA⟩ :=
    midpoint_exists hs (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hAF hBF hsub
  exact ⟨M, hMF,
    sub_trans (sub_listUnion_of_mem (by simp)) hBM,
    sub_trans (sub_listUnion_of_mem (by simp)) hBM,
    sub_trans hMA (listInter_sub_of_mem (by simp)),
    sub_trans hMA (listInter_sub_of_mem (by simp))⟩

-- ============================================================================
-- Section 4: Simplified case analysis (Lemmas 5 and 6)
-- ============================================================================

/-- Lemma 5 (`lem:simplified case analysis`):
    If `A' ∉ F`, `A' ⊂ A ∈ F`, and `A'` is maximal in an N of `F ∪ {A'}`,
    then we can find a maximal-position N of `F ∪ {A'}` whose other maximal
    element `M` also satisfies `M ⊂ A`. -/
theorem simplified_max {n : Nat} {F : List (SetN n)} (hs : isNSaturated F)
    {A' A : SetN n} (hAF : A ∈ F) (hAA' : ssub A' A) (hmax : isMaxN F A') :
    (∃ a b d, a ∈ F ∧ b ∈ F ∧ d ∈ F ∧ isN a b A' d ∧ ssub d A) ∨
    (∃ a b c, a ∈ F ∧ b ∈ F ∧ c ∈ F ∧ isN a b c A' ∧ ssub c A) := by
  rcases hmax with ⟨a, b, d, ha, hb, hd, hab', hbb', hbd, hab, had, hA'd⟩ |
                   ⟨a, b, c, ha, hb, hc, hac, hbc, hbA', hab, haA', hcA'⟩
  · -- A' is max1 (comparable to both a, b); check d vs A
    have hdA : ssub d A := by
      rcases trichotomy d A with heq | hlt | hgt | hinc
      · exfalso; subst heq; exact hA'd.1 hAA'.1
      · exact hlt
      · exact False.elim (hA'd.1 (sub_trans hAA'.1 hgt.1))
      · exfalso
        exact not_isN_of_free hs.2.1 ha hb hAF hd
          ⟨ssub_trans hab' hAA', ssub_trans hbb' hAA', hbd, hab, had, inc_symm hinc⟩
    exact Or.inl ⟨a, b, d, ha, hb, hd, ⟨hab', hbb', hbd, hab, had, hA'd⟩, hdA⟩
  · -- A' is max2 (comparable only to b); check c vs A
    by_cases hcomp : comp c A
    · rcases hcomp with hcA | hAc
      · have hlt : ssub c A := ⟨hcA, fun heq => hcA'.2 (heq ▸ hAA'.1)⟩
        exact Or.inr ⟨a, b, c, ha, hb, hc, ⟨hac, hbc, hbA', hab, haA', hcA'⟩, hlt⟩
      · exact False.elim (hcA'.2 (sub_trans hAA'.1 hAc))
    · have hcA_inc : inc c A := by
        rcases inc_or_comp c A with h | h
        · exact False.elim (hcomp h)
        · exact h
      -- Avoid {a, b, c, A} forming N => a comparable to A => a ⊂ A
      have haA : ssub a A := by
        rcases trichotomy a A with heq | hlt | hgt | hinc
        · exfalso; subst heq; exact haA'.2 hAA'.1
        · exact hlt
        · exact False.elim (haA'.2 (sub_trans hAA'.1 hgt.1))
        · exfalso
          exact not_isN_of_free hs.2.1 ha hb hc hAF
            ⟨hac, hbc, ssub_trans hbA' hAA', hab, hinc, hcA_inc⟩
      -- Butterfly {a, b} < {c, A}
      obtain ⟨M, hMF, haM, hbM, hMc, hMA⟩ :=
        butterfly_midpoint hs ha hb hc hAF hac.1 haA.1 hbc.1 (sub_trans hbA'.1 hAA'.1)
      have haM' : ssub a M := ⟨haM, fun heq => hab.2 (heq ▸ hbM)⟩
      have hbM' : ssub b M := ⟨hbM, fun heq => hab.1 (heq ▸ haM)⟩
      have hMA' : ssub M A := ⟨hMA, fun heq => hcA_inc.2 (heq ▸ hMc)⟩
      have hM_inc_A' : inc M A' := by
        constructor
        · intro h; exact haA'.1 (sub_trans haM h)
        · intro h; exact hcA'.2 (sub_trans h hMc)
      exact Or.inr ⟨a, b, M, ha, hb, hMF,
        ⟨haM', hbM', hbA', hab, haA', hM_inc_A'⟩, hMA'⟩

/-- Lemma 6 (`lem:simplified case analysis2`):
    Dual of `simplified_max`. If `B ⊂ B'`, `B ∈ F`, and `B'` is minimal in an N
    of `F ∪ {B'}`, then we can find a minimal-position N of `F ∪ {B'}` whose
    other minimal element `M` also satisfies `B ⊂ M`. -/
theorem simplified_min {n : Nat} {F : List (SetN n)} (hs : isNSaturated F)
    {B' B : SetN n} (hBF : B ∈ F) (hBB' : ssub B B') (hmin : isMinN F B') :
    (∃ b c d, b ∈ F ∧ c ∈ F ∧ d ∈ F ∧ isN B' b c d ∧ ssub B b) ∨
    (∃ a c d, a ∈ F ∧ c ∈ F ∧ d ∈ F ∧ isN a B' c d ∧ ssub B a) := by
  have hs' := isNSaturated_map_sCompl hs
  have hmax' : isMaxN (F.map sCompl) (sCompl B') := by
    rcases hmin with ⟨b, c, d, hb, hc, hd, hn⟩ | ⟨a, c, d, ha, hc, hd, hn⟩
    · exact Or.inr ⟨sCompl d, sCompl c, sCompl b,
        List.mem_map_of_mem hd, List.mem_map_of_mem hc, List.mem_map_of_mem hb, isN_sCompl hn⟩
    · exact Or.inl ⟨sCompl d, sCompl c, sCompl a,
        List.mem_map_of_mem hd, List.mem_map_of_mem hc, List.mem_map_of_mem ha, isN_sCompl hn⟩
  have hres := simplified_max hs' (List.mem_map_of_mem hBF) (ssub_sCompl_iff.mpr hBB') hmax'
  rcases hres with ⟨a', b', d', ha', hb', hd', hn, hdB⟩ | ⟨a', b', c', ha', hb', hc', hn, hcB⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hd'
    exact Or.inr ⟨d, b, a, hd, hb, ha, isN_sCompl_iff.mp hn, ssub_sCompl_iff.mp hdB⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    exact Or.inl ⟨c, b, a, hc, hb, ha, isN_sCompl_iff.mp hn, ssub_sCompl_iff.mp hcB⟩

-- ============================================================================
-- Section 5: Components, Lemma 1, and Lemma 4 (universal midpoint in G)
-- ============================================================================

noncomputable def isInner {n : Nat} (F : List (SetN n)) (X : SetN n) : Prop :=
  X ∈ F ∧ X ≠ sEmpty n ∧ X ≠ sFull n

noncomputable def innerList {n : Nat} (F : List (SetN n)) : List (SetN n) :=
  open Classical in F.filter (fun X => decide (X ≠ sEmpty n ∧ X ≠ sFull n))

theorem mem_innerList {n : Nat} {F : List (SetN n)} {X : SetN n} :
    X ∈ innerList F ↔ X ∈ F ∧ X ≠ sEmpty n ∧ X ≠ sFull n := by
  classical
  simp [innerList]

theorem innerList_nodup {n : Nat} {F : List (SetN n)} (hnd : F.Nodup) :
    (innerList F).Nodup := by
  classical
  exact nodup_filter_ok _ hnd

theorem inner_exists {n : Nat} (hn : 3 ≤ n) {F : List (SetN n)} (hs : isNSaturated F) :
    ∃ X, X ∈ innerList F := by
  by_cases hex : ∃ X, X ∈ innerList F
  · exact hex
  · exfalso
    let s0 : SetN n := sSingle ⟨0, by omega⟩
    have hs0_neE : s0 ≠ sEmpty n := sSingle_ne_empty _
    have hs0_neF : s0 ≠ sFull n := sSingle_ne_full (by omega) _
    have hs0_nmem : s0 ∉ F := fun h => hex ⟨s0, mem_innerList.mpr ⟨h, hs0_neE, hs0_neF⟩⟩
    have honly : ∀ X ∈ s0 :: F, X ≠ sEmpty n → X ≠ sFull n → X = s0 := by
      intro X hX hE hFl
      cases List.mem_cons.mp hX with
      | inl heq => exact heq
      | inr hXF => exact False.elim (hex ⟨X, mem_innerList.mpr ⟨hXF, hE, hFl⟩⟩)
    obtain ⟨a, b, c, d, ha, hb, hc, hd, hN⟩ := hs.2.2 s0 hs0_nmem
    have hnoE := isN_no_empty hN
    have hnoF := isN_no_full hN
    have ha0 := honly a ha hnoE.1 hnoF.1
    have hb0 := honly b hb hnoE.2.1 hnoF.2.1
    exact inc_ne hN.2.2.2.1 (ha0.trans hb0.symm)

inductive Reach {n : Nat} (F : List (SetN n)) : SetN n → SetN n → Prop
  | refl {X} : X ∈ innerList F → Reach F X X
  | step {X Y Z} : Reach F X Y → Z ∈ innerList F → comp Y Z → Reach F X Z

theorem Reach_mem_left {n : Nat} {F : List (SetN n)} {X Y : SetN n} (h : Reach F X Y) :
    X ∈ innerList F := by
  induction h with
  | refl hx => exact hx
  | step _ _ _ ih => exact ih

theorem Reach_mem_right {n : Nat} {F : List (SetN n)} {X Y : SetN n} (h : Reach F X Y) :
    Y ∈ innerList F := by
  induction h with
  | refl hx => exact hx
  | step _ hz _ _ => exact hz

theorem Reach_trans {n : Nat} {F : List (SetN n)} {X Y Z : SetN n}
    (h1 : Reach F X Y) (h2 : Reach F Y Z) : Reach F X Z := by
  induction h2 with
  | refl _ => exact h1
  | step _ hz hcyz ih => exact Reach.step ih hz hcyz

theorem comp_symm {n : Nat} {X Y : SetN n} (h : comp X Y) : comp Y X :=
  h.elim Or.inr Or.inl

theorem Reach_symm {n : Nat} {F : List (SetN n)} {X Y : SetN n} (h : Reach F X Y) :
    Reach F Y X := by
  induction h with
  | refl hx => exact Reach.refl hx
  | step hxy hz hcyz ih =>
    exact Reach_trans (Reach.step (Reach.refl hz) (Reach_mem_right hxy) (comp_symm hcyz)) ih

-- Comparability paths for Lemma 1
def isCompPath {n : Nat} (G : List (SetN n)) : SetN n → List (SetN n) → SetN n → Prop
  | X, [], Y => X = Y ∧ X ∈ G
  | X, Z :: rest, Y => X ∈ G ∧ Z ∈ G ∧ comp X Z ∧ isCompPath G Z rest Y

theorem isCompPath_of_Reach {n : Nat} {F : List (SetN n)} {X Y : SetN n} (h : Reach F X Y) :
    ∃ p : List (SetN n), isCompPath (innerList F) X p Y := by
  induction h with
  | refl hx => exact ⟨[], rfl, hx⟩
  | step hxy hz hcyz ih =>
    obtain ⟨p, hp⟩ := ih
    have snoc_path : ∀ {A B W : SetN n} (q : List (SetN n)),
        isCompPath (innerList F) A q B → comp B W → W ∈ innerList F →
        isCompPath (innerList F) A (q ++ [W]) W := by
      intro A B W q
      induction q generalizing A with
      | nil =>
        intro ⟨heq, hAG⟩ hBW hWG; subst heq
        exact ⟨hAG, hWG, hBW, rfl, hWG⟩
      | cons V vs ihq =>
        intro ⟨hAG, hVG, hc, hrest⟩ hBW hWG
        exact ⟨hAG, hVG, hc, ihq hrest hBW hWG⟩
    exact ⟨p ++ [_], snoc_path p hp hcyz hz⟩

theorem compPath_mem_inner {n : Nat} {G : List (SetN n)} {X Y : SetN n} {p : List (SetN n)}
    (hp : isCompPath G X p Y) : ∀ W ∈ p, W ∈ G := by
  induction p generalizing X with
  | nil => intro _ hw; cases hw
  | cons Z zs ih =>
    intro W hw
    cases List.mem_cons.mp hw with
    | inl heq => exact heq ▸ hp.2.1
    | inr hm => exact ih hp.2.2.2 W hm

theorem compPath_drop_to {n : Nat} {G : List (SetN n)} {X Y : SetN n} {p : List (SetN n)}
    (hp : isCompPath G X p Y) :
    ∀ W ∈ p, ∃ q, isCompPath G W q Y ∧ q.length < p.length := by
  induction p generalizing X with
  | nil => intro _ hw; cases hw
  | cons Z zs ih =>
    intro W hw
    cases List.mem_cons.mp hw with
    | inl heq =>
      subst heq
      exact ⟨zs, hp.2.2.2, by simp⟩
    | inr hm =>
      obtain ⟨q, hq, hlen⟩ := ih hp.2.2.2 W hm
      exact ⟨q, hq, by simp; omega⟩

-- Clean Lemma 1 via strong induction on path length:
theorem min_sub_max_aux {n : Nat} {F : List (SetN n)} (hs : isNSaturated F)
    {S T : SetN n}
    (hSmin : ∀ W ∈ innerList F, ssub W S → False)
    (hTmax : ∀ W ∈ innerList F, ssub T W → False) :
    ∀ k : Nat, ∀ p : List (SetN n),
      isCompPath (innerList F) S p T → p.length ≤ k → sub S T := by
  intro k
  induction k with
  | zero =>
    intro p hp hlen
    match p with
    | [] => exact hp.1 ▸ sub_refl S
    | _ :: _ => simp at hlen
  | succ k ih =>
    intro p hp hlen
    by_cases hST : sub S T
    · exact hST
    · exfalso
      match p with
      | [] => exact hST (hp.1 ▸ sub_refl S)
      | [X] =>
        have hXT : X = T := hp.2.2.2.1
        have hTG : T ∈ innerList F := hXT ▸ hp.2.1
        have hc : comp S T := hXT ▸ hp.2.2.1
        rcases hc with h1 | h2
        · exact hST h1
        · rcases eq_or_ssub_of_sub h2 with heq | hss
          · exact hST (heq ▸ sub_refl S)
          · exact hSmin T hTG hss
      | [X, Y] =>
        have hYT : Y = T := hp.2.2.2.2.2.2.1
        have h1 : sub S X := by
          rcases hp.2.2.1 with h | h
          · exact h
          · rcases eq_or_ssub_of_sub h with heq | hss
            · exact heq ▸ sub_refl S
            · exact False.elim (hSmin X hp.2.1 hss)
        have h2 : sub X T := by
          rcases (hYT ▸ hp.2.2.2.2.2.1 : comp X T) with h | h
          · exact h
          · rcases eq_or_ssub_of_sub h with heq | hss
            · exact heq ▸ sub_refl T
            · exact False.elim (hTmax X hp.2.1 hss)
        exact hST (sub_trans h1 h2)
      | X2 :: X3 :: X4 :: rest =>
        have hSG : S ∈ innerList F := hp.1
        have hX2G : X2 ∈ innerList F := hp.2.1
        have hcS2 : comp S X2 := hp.2.2.1
        have hp2 := hp.2.2.2
        have hX3G : X3 ∈ innerList F := hp2.2.1
        have hc23 : comp X2 X3 := hp2.2.2.1
        have hp3 := hp2.2.2.2
        have hX4G : X4 ∈ innerList F := hp3.2.1
        have hc34 : comp X3 X4 := hp3.2.2.1
        have hp4 := hp3.2.2.2
        have hSF := (mem_innerList.mp hSG).1
        have hX2F := (mem_innerList.mp hX2G).1
        have hX3F := (mem_innerList.mp hX3G).1
        have hX4F := (mem_innerList.mp hX4G).1
        -- No shortcuts:
        have hnoS3 : ¬ comp S X3 := fun hc =>
          hST (ih (X3 :: X4 :: rest) ⟨hSG, hX3G, hc, hX3G, hX4G, hc34, hp4⟩ (by simp at hlen ⊢; omega))
        have hnoS4 : ¬ comp S X4 := fun hc =>
          hST (ih (X4 :: rest) ⟨hSG, hX4G, hc, hp4⟩ (by simp at hlen ⊢; omega))
        have hno24 : ¬ comp X2 X4 := fun hc =>
          hST (ih (X2 :: X4 :: rest) ⟨hSG, hX2G, hcS2, hX2G, hX4G, hc, hp4⟩ (by simp at hlen ⊢; omega))
        have hincS3 : inc S X3 := (inc_or_comp S X3).resolve_left hnoS3
        have hincS4 : inc S X4 := (inc_or_comp S X4).resolve_left hnoS4
        have hinc24 : inc X2 X4 := (inc_or_comp X2 X4).resolve_left hno24
        -- Alternating directions: S ⊂ X2, X3 ⊂ X2, X3 ⊂ X4
        have hSX2 : ssub S X2 := by
          have hne : S ≠ X2 := fun heq => hnoS3 (heq ▸ hc23)
          rcases hcS2 with h1 | h2
          · exact ⟨h1, hne⟩
          · exact False.elim (hSmin X2 hX2G ⟨h2, hne.symm⟩)
        have hX3X2 : ssub X3 X2 := by
          have hne : X2 ≠ X3 := fun heq => hnoS3 (heq ▸ hcS2)
          rcases hc23 with h1 | h2
          · exact False.elim (hincS3.1 (sub_trans hSX2.1 h1))
          · exact ⟨h2, hne.symm⟩
        have hX3X4 : ssub X3 X4 := by
          have hne : X3 ≠ X4 := fun heq => hno24 (heq ▸ hc23)
          rcases hc34 with h1 | h2
          · exact ⟨h1, hne⟩
          · exact False.elim (hinc24.2 (sub_trans h2 hX3X2.1))
        exact not_isN_of_free hs.2.1 hSF hX3F hX2F hX4F
          ⟨hSX2, hX3X2, hX3X4, hincS3, hincS4, hinc24⟩

theorem min_sub_max_comp {n : Nat} {F : List (SetN n)} (hs : isNSaturated F)
    {S T : SetN n} (hreach : Reach F S T)
    (hSmin : ∀ W ∈ innerList F, ssub W S → False)
    (hTmax : ∀ W ∈ innerList F, ssub T W → False) :
    sub S T := by
  obtain ⟨p, hp⟩ := isCompPath_of_Reach hreach
  exact min_sub_max_aux hs hSmin hTmax p.length p hp (Nat.le_refl _)

-- Connected component G anchored at X0 ∈ innerList F
noncomputable def compList {n : Nat} (F : List (SetN n)) (X0 : SetN n) : List (SetN n) :=
  open Classical in (innerList F).filter (fun Y => decide (Reach F X0 Y))

theorem mem_compList {n : Nat} {F : List (SetN n)} {X0 Y : SetN n} :
    Y ∈ compList F X0 ↔ Y ∈ innerList F ∧ Reach F X0 Y := by
  classical simp [compList]

theorem compList_nodup {n : Nat} {F : List (SetN n)} (hnd : F.Nodup) (X0 : SetN n) :
    (compList F X0).Nodup := by
  classical exact nodup_filter_ok _ (innerList_nodup hnd)

theorem compList_mem_F {n : Nat} {F : List (SetN n)} {X0 Y : SetN n} (h : Y ∈ compList F X0) :
    Y ∈ F := (mem_innerList.mp (mem_compList.mp h).1).1

theorem compList_ne_empty {n : Nat} {F : List (SetN n)} {X0 Y : SetN n} (h : Y ∈ compList F X0) :
    Y ≠ sEmpty n := (mem_innerList.mp (mem_compList.mp h).1).2.1

theorem compList_ne_full {n : Nat} {F : List (SetN n)} {X0 Y : SetN n} (h : Y ∈ compList F X0) :
    Y ≠ sFull n := (mem_innerList.mp (mem_compList.mp h).1).2.2

theorem compList_closed {n : Nat} {F : List (SetN n)} {X0 X Y : SetN n}
    (hX : X ∈ compList F X0) (hY : Y ∈ F) (hYE : Y ≠ sEmpty n) (hYF : Y ≠ sFull n)
    (hc : comp X Y) : Y ∈ compList F X0 := by
  have hYi : Y ∈ innerList F := mem_innerList.mpr ⟨hY, hYE, hYF⟩
  exact mem_compList.mpr ⟨hYi, Reach.step (mem_compList.mp hX).2 hYi hc⟩

theorem compList_map_sCompl {n : Nat} {F : List (SetN n)} {X0 : SetN n} :
    ∀ Y, Y ∈ compList (F.map sCompl) (sCompl X0) ↔ sCompl Y ∈ compList F X0 := by
  have hinner : ∀ Z, Z ∈ innerList (F.map sCompl) ↔ sCompl Z ∈ innerList F := by
    intro Z
    simp only [mem_innerList]
    constructor
    · intro ⟨hm, hE, hFl⟩
      obtain ⟨W, hW, heq⟩ := List.mem_map.mp hm
      have hZW : sCompl Z = W := by rw [← heq, sCompl_invol]
      exact ⟨hZW ▸ hW,
        fun h => hFl (by rw [← sCompl_invol Z, h]; rfl),
        fun h => hE (by rw [← sCompl_invol Z, h]; rfl)⟩
    · intro ⟨hm, hE, hFl⟩
      exact ⟨by simpa [sCompl_invol] using List.mem_map_of_mem (f := sCompl) hm,
        fun h => hFl (by rw [← sCompl_invol Z, h]; rfl),
        fun h => hE (by rw [← sCompl_invol Z, h]; rfl)⟩
  have hreach : ∀ {A B}, Reach (F.map sCompl) A B → Reach F (sCompl A) (sCompl B) := by
    intro A B hr
    induction hr with
    | refl hx => exact Reach.refl ((hinner _).mp hx)
    | step _ hz hc ih => exact Reach.step ih ((hinner _).mp hz) (comp_sCompl_iff.mpr hc)
  have hreach_inv : ∀ {A B}, Reach F A B → Reach (F.map sCompl) (sCompl A) (sCompl B) := by
    intro A B hr
    induction hr with
    | refl hx => exact Reach.refl ((hinner _).mpr (by simpa [sCompl_invol] using hx))
    | step _ hz hc ih =>
      exact Reach.step ih ((hinner _).mpr (by simpa [sCompl_invol] using hz)) (comp_sCompl_iff.mpr hc)
  intro Y
  simp only [mem_compList]
  constructor
  · intro ⟨hi, hr⟩
    exact ⟨(hinner Y).mp hi, by simpa [sCompl_invol] using hreach hr⟩
  · intro ⟨hi, hr⟩
    exact ⟨(hinner Y).mpr hi, by simpa [sCompl_invol] using hreach_inv hr⟩

theorem compList_length_sCompl {n : Nat} {F : List (SetN n)} (hnd : F.Nodup) (X0 : SetN n) :
    (compList (F.map sCompl) (sCompl X0)).length = (compList F X0).length := by
  classical
  have hnd1 := compList_nodup (nodup_map_inj (fun _ _ h => sCompl_inj h) hnd) (sCompl X0)
  have hnd2 := nodup_map_inj (fun _ _ h => sCompl_inj h) (compList_nodup hnd X0)
  have heq : ∀ Z, Z ∈ compList (F.map sCompl) (sCompl X0) ↔ Z ∈ (compList F X0).map sCompl := by
    intro Z
    rw [compList_map_sCompl]
    constructor
    · intro hm; simpa [sCompl_invol] using List.mem_map_of_mem (f := sCompl) hm
    · intro hm; obtain ⟨W, hW, heq⟩ := List.mem_map.mp hm; simpa [← heq, sCompl_invol] using hW
  have le_of_sub : ∀ {α : Type} [DecidableEq α] {l1 l2 : List α}, l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
    intro α _ l1 l2 h1 hs1
    induction l1 generalizing l2 with
    | nil => simp
    | cons a as ih =>
      have ⟨hani, has⟩ := List.nodup_cons.mp h1
      have ha2 : a ∈ l2 := hs1 a List.mem_cons_self
      have hsub2 : ∀ x ∈ as, x ∈ l2.erase a := by
        intro x hx
        have hxa : x ≠ a := fun heq => hani (heq ▸ hx)
        exact (List.mem_erase_of_ne hxa).mpr (hs1 x (List.mem_cons_of_mem a hx))
      have hlen := ih has hsub2
      have hle : (l2.erase a).length + 1 = l2.length := length_erase_pos ha2
      simp only [List.length_cons]; omega
  have h1 := le_of_sub hnd1 (fun Z hZ => (heq Z).mp hZ)
  have h2 := le_of_sub hnd2 (fun Z hZ => (heq Z).mpr hZ)
  rw [List.length_map] at h1 h2
  omega

-- Outside set U = F \ (G u {empty, [n]})
noncomputable def outList {n : Nat} (F G : List (SetN n)) : List (SetN n) :=
  open Classical in F.filter (fun X => decide (X ≠ sEmpty n ∧ X ≠ sFull n ∧ X ∉ G))

theorem mem_outList {n : Nat} {F G : List (SetN n)} {X : SetN n} :
    X ∈ outList F G ↔ X ∈ F ∧ X ≠ sEmpty n ∧ X ≠ sFull n ∧ X ∉ G := by
  classical simp [outList]

theorem outList_nodup {n : Nat} {F G : List (SetN n)} (hnd : F.Nodup) :
    (outList F G).Nodup := by
  classical exact nodup_filter_ok _ hnd

theorem length_eq_G_add_U_add_2 {n : Nat} (hn : 1 ≤ n) {F : List (SetN n)} (hs : isNSaturated F)
    (X0 : SetN n) :
    F.length = (compList F X0).length + (outList F (compList F X0)).length + 2 := by
  classical
  let G := compList F X0
  let U := outList F G
  have hpart : ∀ X ∈ F, X = sEmpty n ∨ X = sFull n ∨ X ∈ G ∨ X ∈ U := by
    intro X hXF
    by_cases hE : X = sEmpty n
    · exact Or.inl hE
    · by_cases hFl : X = sFull n
      · exact Or.inr (Or.inl hFl)
      · by_cases hG : X ∈ G
        · exact Or.inr (Or.inr (Or.inl hG))
        · exact Or.inr (Or.inr (Or.inr (mem_outList.mpr ⟨hXF, hE, hFl, hG⟩)))
  let all := sEmpty n :: sFull n :: (G ++ U)
  have hall_nd : all.Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨compList_nodup hs.1 X0, outList_nodup hs.1, ?_⟩⟩⟩
    · simp only [List.mem_cons, List.mem_append, not_or]
      exact ⟨sEmpty_ne_sFull hn,
        fun h => compList_ne_empty h rfl,
        fun h => (mem_outList.mp h).2.1 rfl⟩
    · simp only [List.mem_append, not_or]
      exact ⟨fun h => compList_ne_full h rfl,
        fun h => (mem_outList.mp h).2.2.1 rfl⟩
    · intro a ha b hb heq
      exact (mem_outList.mp (heq ▸ hb)).2.2.2 ha
  have le_of_sub : ∀ {α : Type} [DecidableEq α] {l1 l2 : List α}, l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
    intro α _ l1 l2 h1 hs1
    induction l1 generalizing l2 with
    | nil => simp
    | cons a as ih =>
      have ⟨hani, has⟩ := List.nodup_cons.mp h1
      have ha2 : a ∈ l2 := hs1 a List.mem_cons_self
      have hsub2 : ∀ x ∈ as, x ∈ l2.erase a := by
        intro x hx
        have hxa : x ≠ a := fun heq => hani (heq ▸ hx)
        exact (List.mem_erase_of_ne hxa).mpr (hs1 x (List.mem_cons_of_mem a hx))
      have hlen := ih has hsub2
      have hle : (l2.erase a).length + 1 = l2.length := length_erase_pos ha2
      simp only [List.length_cons]; omega
  have h1 : F.length ≤ all.length := le_of_sub hs.1 (fun X hX => by
    rcases hpart X hX with rfl | rfl | hG | hU
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hG))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hU)))
  have h2 : all.length ≤ F.length := le_of_sub hall_nd (fun X hX => by
    rcases List.mem_cons.mp hX with rfl | hX1
    · exact empty_mem_of_sat hs
    · rcases List.mem_cons.mp hX1 with rfl | hX2
      · exact full_mem_of_sat hs
      · rcases List.mem_append.mp hX2 with hG | hU
        · exact compList_mem_F hG
        · exact (mem_outList.mp hU).1)
  have hlen : all.length = G.length + U.length + 2 := by
    simp [all, List.length_append]
  change F.length = G.length + U.length + 2
  omega

-- Helper: minimal and maximal elements of G
theorem exists_min_below {n : Nat} (G : List (SetN n)) :
    ∀ k : Nat, ∀ X ∈ G, sCard X ≤ k →
      ∃ B ∈ G, sub B X ∧ ∀ W ∈ G, ssub W B → False := by
  intro k
  induction k with
  | zero =>
    intro X hX hk
    refine ⟨X, hX, sub_refl X, ?_⟩
    intro W _ hss
    have := sCard_lt_of_ssub hss; omega
  | succ k ih =>
    intro X hX hk
    by_cases hex : ∃ W ∈ G, ssub W X
    · obtain ⟨W, hWG, hWX⟩ := hex
      have hlt := sCard_lt_of_ssub hWX
      obtain ⟨B, hBG, hBW, hBmin⟩ := ih W hWG (by omega)
      exact ⟨B, hBG, sub_trans hBW hWX.1, hBmin⟩
    · exact ⟨X, hX, sub_refl X, fun W hW hss => hex ⟨W, hW, hss⟩⟩

theorem exists_max_above {n : Nat} (G : List (SetN n)) :
    ∀ k : Nat, ∀ X ∈ G, n - sCard X ≤ k →
      ∃ A ∈ G, sub X A ∧ ∀ W ∈ G, ssub A W → False := by
  intro k
  induction k with
  | zero =>
    intro X hX hk
    refine ⟨X, hX, sub_refl X, ?_⟩
    intro W _ hss
    have hlt := sCard_lt_of_ssub hss
    have hle : sCard W ≤ n := by
      have := sCard_mono (sub_full W); rw [sCard_full] at this; exact this
    omega
  | succ k ih =>
    intro X hX hk
    by_cases hex : ∃ W ∈ G, ssub X W
    · obtain ⟨W, hWG, hXW⟩ := hex
      have hlt := sCard_lt_of_ssub hXW
      obtain ⟨A, hAG, hWA, hAmax⟩ := ih W hWG (by omega)
      exact ⟨A, hAG, sub_trans hXW.1 hWA, hAmax⟩
    · exact ⟨X, hX, sub_refl X, fun W hW hss => hex ⟨W, hW, hss⟩⟩

/-- Lemma 4 (generalized with optional upper bound `U0`):
    Given a component `G = compList F X0` and any `U0 ∈ F` lying between all
    minimal and all maximal elements of `G`, there exists `M ∈ G` with `sub M U0`
    that is comparable to every element of `G` and satisfies `sub B M ∧ sub M A`
    for all minimal `B` and maximal `A` of `G`. -/
theorem exists_universal_below {n : Nat} {F : List (SetN n)} (hs : isNSaturated F)
    {X0 : SetN n} (hX0 : X0 ∈ innerList F)
    {U0 : SetN n} (hU0F : U0 ∈ F)
    (hU0_lo : ∀ B ∈ compList F X0, (∀ W ∈ compList F X0, ssub W B → False) → sub B U0)
    (hU0_hi : ∀ A ∈ compList F X0, (∀ W ∈ compList F X0, ssub A W → False) → sub U0 A) :
    ∃ M ∈ compList F X0, sub M U0 ∧
      (∀ X ∈ compList F X0, comp M X) ∧
      (∀ B ∈ compList F X0, (∀ W ∈ compList F X0, ssub W B → False) → sub B M) ∧
      (∀ A ∈ compList F X0, (∀ W ∈ compList F X0, ssub A W → False) → sub M A) := by
  classical
  let G := compList F X0
  let mins := G.filter (fun B => decide (∀ W ∈ G, ssub W B → False))
  let maxs := G.filter (fun A => decide (∀ W ∈ G, ssub A W → False))
  have hmem_mins : ∀ B, B ∈ mins ↔ B ∈ G ∧ ∀ W ∈ G, ssub W B → False := by simp [mins]
  have hmem_maxs : ∀ A, A ∈ maxs ↔ A ∈ G ∧ ∀ W ∈ G, ssub A W → False := by simp [maxs]
  have hX0G : X0 ∈ G := mem_compList.mpr ⟨hX0, Reach.refl hX0⟩
  obtain ⟨B0, hB0G, _, hB0min⟩ := exists_min_below G (sCard X0) X0 hX0G (Nat.le_refl _)
  obtain ⟨A0, hA0G, _, hA0max⟩ := exists_max_above G (n - sCard X0) X0 hX0G (Nat.le_refl _)
  have hmins_ne : mins ≠ [] := fun heq => by
    have := (hmem_mins B0).mpr ⟨hB0G, hB0min⟩; rw [heq] at this; cases this
  have hmaxs_ne : maxs ≠ [] := fun heq => by
    have := (hmem_maxs A0).mpr ⟨hA0G, hA0max⟩; rw [heq] at this; cases this
  have hmin_F : ∀ B ∈ mins, B ∈ F := fun B hB => compList_mem_F ((hmem_mins B).mp hB).1
  have hmax_F : ∀ A ∈ maxs, A ∈ F := fun A hA => compList_mem_F ((hmem_maxs A).mp hA).1
  have hbetween_U0 : sub (listUnion mins) U0 ∧ sub U0 (listInter maxs) :=
    ⟨listUnion_sub (fun B hB => hU0_lo B ((hmem_mins B).mp hB).1 ((hmem_mins B).mp hB).2),
     sub_listInter (fun A hA => hU0_hi A ((hmem_maxs A).mp hA).1 ((hmem_maxs A).mp hA).2)⟩
  -- Pick minimal M ∈ F with listUnion mins ⊆ M ⊆ listInter maxs and M ⊆ U0
  have pick_min : ∀ k : Nat, ∀ C ∈ F,
      sub (listUnion mins) C → sub C (listInter maxs) → sub C U0 → sCard C ≤ k →
      ∃ M ∈ F, sub (listUnion mins) M ∧ sub M (listInter maxs) ∧ sub M U0 ∧
        ∀ M' ∈ F, sub (listUnion mins) M' → sub M' (listInter maxs) → ssub M' M → False := by
    intro k
    induction k with
    | zero =>
      intro C hCF hlo hhi hCU hk
      exact ⟨C, hCF, hlo, hhi, hCU, fun M' _ _ _ hss => by have := sCard_lt_of_ssub hss; omega⟩
    | succ k ih =>
      intro C hCF hlo hhi hCU hk
      by_cases hex : ∃ M' ∈ F, sub (listUnion mins) M' ∧ sub M' (listInter maxs) ∧ ssub M' C
      · obtain ⟨M', hM'F, hlo', hhi', hss⟩ := hex
        have hlt := sCard_lt_of_ssub hss
        exact ih M' hM'F hlo' hhi' (sub_trans hss.1 hCU) (by omega)
      · exact ⟨C, hCF, hlo, hhi, hCU, fun M' hM'F hlo' hhi' hss => hex ⟨M', hM'F, hlo', hhi', hss⟩⟩
  obtain ⟨M, hMF, hMlo, hMhi, hMU0, hMmin⟩ :=
    pick_min (sCard U0) U0 hU0F hbetween_U0.1 hbetween_U0.2 (sub_refl U0) (Nat.le_refl _)
  -- Show M ∈ G
  have hB0M : sub B0 M := sub_trans (sub_listUnion_of_mem ((hmem_mins B0).mpr ⟨hB0G, hB0min⟩)) hMlo
  have hMA0 : sub M A0 := sub_trans hMhi (listInter_sub_of_mem ((hmem_maxs A0).mpr ⟨hA0G, hA0max⟩))
  have hMneE : M ≠ sEmpty n := fun heq => compList_ne_empty hB0G (sub_antisymm (heq ▸ hB0M) (sub_empty B0))
  have hMneF : M ≠ sFull n := fun heq => compList_ne_full hA0G (sub_antisymm (sub_full A0) (heq ▸ hMA0))
  have hMG : M ∈ G := compList_closed hB0G hMF hMneE hMneF (Or.inl hB0M)
  -- Show every X ∈ G is comparable to M
  have hMcomp : ∀ X ∈ G, comp M X := by
    intro X hXG
    rcases inc_or_comp M X with hc | hinc
    · exact hc
    · exfalso
      by_cases hBX : sub (listUnion mins) X
      · -- Apply Lemma 3 to {M, X} and mins
        have hsub' : sub (listUnion mins) (listInter [M, X]) :=
          sub_listInter (fun A hA => by
            rcases List.mem_cons.mp hA with rfl | h1
            · exact hMlo
            · rcases List.mem_cons.mp h1 with rfl | h2
              · exact hBX
              · cases h2)
        have hAF' : ∀ A ∈ [M, X], A ∈ F := fun A hA => by
          rcases List.mem_cons.mp hA with rfl | h1
          · exact hMF
          · rcases List.mem_cons.mp h1 with rfl | h2
            · exact compList_mem_F hXG
            · cases h2
        obtain ⟨M', hM'F, hM'lo, hM'hi⟩ :=
          midpoint_exists hs (List.cons_ne_nil _ _) hmins_ne hAF' hmin_F hsub'
        have hM'M : sub M' M := sub_trans hM'hi (listInter_sub_of_mem (by simp))
        have hM'X : sub M' X := sub_trans hM'hi (listInter_sub_of_mem (by simp))
        have hM'ne : M' ≠ M := fun heq => hinc.1 (heq ▸ hM'X)
        exact hMmin M' hM'F hM'lo (sub_trans hM'M hMhi) ⟨hM'M, hM'ne⟩
      · -- Some Bj in mins is not below X; pick B1 in mins below X
        obtain ⟨Bj, hBjmins, hBjX⟩ := listUnion_not_sub_exists hBX
        have ⟨hBjG, hBjmin⟩ := (hmem_mins Bj).mp hBjmins
        have hXBj : ¬ sub X Bj := fun h => by
          rcases eq_or_ssub_of_sub h with heq | hss
          · exact hBjX (heq ▸ sub_refl X)
          · exact hBjmin X hXG hss
        obtain ⟨B1, hB1G, hB1X, hB1min⟩ := exists_min_below G (sCard X) X hXG (Nat.le_refl _)
        have hB1mins : B1 ∈ mins := (hmem_mins B1).mpr ⟨hB1G, hB1min⟩
        have hB1M : sub B1 M := sub_trans (sub_listUnion_of_mem hB1mins) hMlo
        have hBjM : sub Bj M := sub_trans (sub_listUnion_of_mem hBjmins) hMlo
        have hB1neX : B1 ≠ X := fun heq => hinc.2 (heq ▸ hB1M)
        have hB1ssX : ssub B1 X := ⟨hB1X, fun heq => hinc.2 (heq ▸ hB1M)⟩
        have hB1ssM : ssub B1 M := ⟨hB1M, fun heq => hinc.1 (heq ▸ hB1X)⟩
        have hBjssM : ssub Bj M := ⟨hBjM, fun heq => hBjmin B1 hB1G (heq ▸ hB1ssM)⟩
        have hB1Bj : inc B1 Bj :=
          ⟨fun h => by
             rcases eq_or_ssub_of_sub h with heq | hss
             · exact hBjX (heq ▸ hB1X)
             · exact hBjmin B1 hB1G hss,
           fun h => by
             rcases eq_or_ssub_of_sub h with heq | hss
             · exact hBjX (heq ▸ hB1X)
             · exact hB1min Bj hBjG hss⟩
        -- Wait: isN B1 Bj M X gives B1 ⊂ M, Bj ⊂ M, Bj ⊂ X (wrong), use isN Bj B1 M X!
        exact not_isN_of_free hs.2.1 (compList_mem_F hBjG) (compList_mem_F hB1G) hMF (compList_mem_F hXG)
          ⟨hBjssM, hB1ssM, hB1ssX, inc_symm hB1Bj, ⟨hBjX, hXBj⟩, hinc⟩
  exact ⟨M, hMG, hMU0, hMcomp,
    fun B hBG hBmin => sub_trans (sub_listUnion_of_mem ((hmem_mins B).mpr ⟨hBG, hBmin⟩)) hMlo,
    fun A hAG hAmax => sub_trans hMhi (listInter_sub_of_mem ((hmem_maxs A).mpr ⟨hAG, hAmax⟩))⟩

-- Clean wrapper: first get ANY midpoint U0 via midpoint_exists, then call exists_universal_below!
theorem exists_universal_pair {n : Nat} {F : List (SetN n)} (hs : isNSaturated F)
    {X0 : SetN n} (hX0 : X0 ∈ innerList F) :
    ∃ M ∈ compList F X0, ∃ M' ∈ compList (F.map sCompl) (sCompl X0),
      (∀ X ∈ compList F X0, comp M X) ∧
      (∀ X ∈ compList (F.map sCompl) (sCompl X0), comp M' X) ∧
      sub M (sCompl M') := by
  classical
  let G := compList F X0
  let mins := G.filter (fun B => decide (∀ W ∈ G, ssub W B → False))
  let maxs := G.filter (fun A => decide (∀ W ∈ G, ssub A W → False))
  have hmem_mins : ∀ B, B ∈ mins ↔ B ∈ G ∧ ∀ W ∈ G, ssub W B → False := by simp [mins]
  have hmem_maxs : ∀ A, A ∈ maxs ↔ A ∈ G ∧ ∀ W ∈ G, ssub A W → False := by simp [maxs]
  have hX0G : X0 ∈ G := mem_compList.mpr ⟨hX0, Reach.refl hX0⟩
  obtain ⟨B0, hB0G, _, hB0min⟩ := exists_min_below G (sCard X0) X0 hX0G (Nat.le_refl _)
  obtain ⟨A0, hA0G, _, hA0max⟩ := exists_max_above G (n - sCard X0) X0 hX0G (Nat.le_refl _)
  have hmins_ne : mins ≠ [] := fun heq => by
    have := (hmem_mins B0).mpr ⟨hB0G, hB0min⟩; rw [heq] at this; cases this
  have hmaxs_ne : maxs ≠ [] := fun heq => by
    have := (hmem_maxs A0).mpr ⟨hA0G, hA0max⟩; rw [heq] at this; cases this
  have hsub_mm : sub (listUnion mins) (listInter maxs) := by
    apply listUnion_sub; intro B hB
    apply sub_listInter; intro A hA
    have ⟨hBG, hBmin⟩ := (hmem_mins B).mp hB
    have ⟨hAG, hAmax⟩ := (hmem_maxs A).mp hA
    have hr : Reach F B A := Reach_trans (Reach_symm (mem_compList.mp hBG).2) (mem_compList.mp hAG).2
    have hBmin' : ∀ W ∈ innerList F, ssub W B → False := fun W hWi hss =>
      hBmin W (mem_compList.mpr ⟨hWi, Reach.step (mem_compList.mp hBG).2 hWi (Or.inr hss.1)⟩) hss
    have hAmax' : ∀ W ∈ innerList F, ssub A W → False := fun W hWi hss =>
      hAmax W (mem_compList.mpr ⟨hWi, Reach.step (mem_compList.mp hAG).2 hWi (Or.inl hss.1)⟩) hss
    exact min_sub_max_comp hs hr hBmin' hAmax'
  obtain ⟨U0, hU0F, hU0lo, hU0hi⟩ := midpoint_exists hs hmaxs_ne hmins_ne
    (fun A hA => compList_mem_F ((hmem_maxs A).mp hA).1)
    (fun B hB => compList_mem_F ((hmem_mins B).mp hB).1) hsub_mm
  obtain ⟨M, hMG, _, hMcomp, hMlo, hMhi⟩ := exists_universal_below hs hX0 hU0F
    (fun B hBG hBmin => sub_trans (sub_listUnion_of_mem ((hmem_mins B).mpr ⟨hBG, hBmin⟩)) hU0lo)
    (fun A hAG hAmax => sub_trans hU0hi (listInter_sub_of_mem ((hmem_maxs A).mpr ⟨hAG, hAmax⟩)))
  -- Apply exists_universal_below to dual family F' with U0' = sCompl M
  have hs' := isNSaturated_map_sCompl hs
  have hX0' : sCompl X0 ∈ innerList (F.map sCompl) := by
    have h1 : X0 ∈ G := hX0G
    have h2 : sCompl X0 ∈ compList (F.map sCompl) (sCompl X0) := by
      rw [compList_map_sCompl]; simpa [sCompl_invol] using h1
    exact (mem_compList.mp h2).1
  have hU0'_lo : ∀ B ∈ compList (F.map sCompl) (sCompl X0),
      (∀ W ∈ compList (F.map sCompl) (sCompl X0), ssub W B → False) → sub B (sCompl M) := by
    intro B hBG' hBmin'
    have hBG : sCompl B ∈ G := (compList_map_sCompl B).mp hBG'
    have hmax : ∀ W ∈ G, ssub (sCompl B) W → False := by
      intro W hWG hss
      have hW' : sCompl W ∈ compList (F.map sCompl) (sCompl X0) := by
        rw [compList_map_sCompl]; simpa [sCompl_invol] using hWG
      exact hBmin' (sCompl W) hW' (by simpa [sCompl_invol] using ssub_sCompl_iff.mpr hss)
    have hsubM := hMhi (sCompl B) hBG hmax
    simpa [sCompl_invol] using sub_sCompl_iff.mpr hsubM
  have hU0'_hi : ∀ A ∈ compList (F.map sCompl) (sCompl X0),
      (∀ W ∈ compList (F.map sCompl) (sCompl X0), ssub A W → False) → sub (sCompl M) A := by
    intro A hAG' hAmax'
    have hAG : sCompl A ∈ G := (compList_map_sCompl A).mp hAG'
    have hmin : ∀ W ∈ G, ssub W (sCompl A) → False := by
      intro W hWG hss
      have hW' : sCompl W ∈ compList (F.map sCompl) (sCompl X0) := by
        rw [compList_map_sCompl]; simpa [sCompl_invol] using hWG
      exact hAmax' (sCompl W) hW' (by simpa [sCompl_invol] using ssub_sCompl_iff.mpr hss)
    have hsubM := hMlo (sCompl A) hAG hmin
    simpa [sCompl_invol] using sub_sCompl_iff.mpr hsubM
  obtain ⟨M', hM'G', hM'sub, hM'comp, _, _⟩ :=
    exists_universal_below hs' hX0' (List.mem_map_of_mem (compList_mem_F hMG)) hU0'_lo hU0'_hi
  exact ⟨M, hMG, M', hM'G', hMcomp, hM'comp, by simpa [sCompl_invol] using sub_sCompl_iff.mpr hM'sub⟩

-- ============================================================================
-- Section 6: Lemma 7 (bad singletons witness X_i, A_i in U)
-- ============================================================================

/-- Upgraded Lemma 7 (`lem:when MU{i} is maximal in N`):
    If `M ∈ G` is comparable to all sets of `G`, `M i = false`, `M ∪ {i} ∉ F`,
    and `M ∪ {i}` is maximal in some N of `F ∪ {M ∪ {i}}`, then there exists
    `X ∈ U = F \ (G ∪ {∅, [n]})` with `X ⊂ M ∪ {i}`, `inc M X`, and `i ∈ X`. -/
theorem bad_plus_witness {n : Nat} {F : List (SetN n)} (_hs : isNSaturated F)
    {X0 M : SetN n} (hMG : M ∈ compList F X0)
    (hMcomp : ∀ W ∈ compList F X0, comp M W)
    {i : Fin n} (hMi : M i = false) (hMiF : sInsert M i ∉ F)
    (hmax : isMaxN F (sInsert M i)) :
    ∃ X ∈ outList F (compList F X0), ssub X (sInsert M i) ∧ inc M X ∧ X i = true := by
  let G := compList F X0
  let Mi := sInsert M i
  have hMMi : ssub M Mi := ssub_sInsert hMi
  have mk_out : ∀ W, W ∈ F → inc M W → W ∈ outList F G := fun W hWF hinc =>
    mem_outList.mpr ⟨hWF, ne_empty_of_inc (inc_symm hinc), ne_full_of_inc (inc_symm hinc),
      fun hWG => by
        rcases hMcomp W hWG with h1 | h2
        · exact hinc.1 h1
        · exact hinc.2 h2⟩
  have i_true : ∀ W, ssub W Mi → inc M W → W i = true := fun W hW hinc => by
    cases hWi : W i
    · exact False.elim (hinc.2 (sub_sInsert_of_false hW.1 hWi))
    · rfl
  rcases hmax with ⟨b, c, a, hbF, hcF, haF, hbMi, hcMi, hca, hbc, hba, hMia⟩ |
                   ⟨a, b, c, haF, hbF, hcF, hab, hbc, hcMi, ha_b, haMi, hbc_inc⟩
  · -- Case 1: isN b c Mi a (b ⊂ Mi, c ⊂ Mi, c ⊂ a, b ⊥ c, b ⊥ a, Mi ⊥ a)
    by_cases hbM : b = M
    · subst hbM
      exact ⟨c, mk_out c hcF hbc, hcMi, hbc, i_true c hcMi hbc⟩
    · by_cases hcM : c = M
      · subst hcM
        exact ⟨b, mk_out b hbF (inc_symm hbc), hbMi, inc_symm hbc, i_true b hbMi (inc_symm hbc)⟩
      · by_cases hboth : inc M a ∧ inc M c
        · exact ⟨c, mk_out c hcF hboth.2, hcMi, hboth.2, i_true c hcMi hboth.2⟩
        · have hca_G : c ∈ G ∧ a ∈ G := by
            have hnoEc := (isN_no_empty ⟨hbMi, hcMi, hca, hbc, hba, hMia⟩).2.1
            have hnoFc := (isN_no_full ⟨hbMi, hcMi, hca, hbc, hba, hMia⟩).2.1
            have hnoEa := (isN_no_empty ⟨hbMi, hcMi, hca, hbc, hba, hMia⟩).2.2.2
            have hnoFa := (isN_no_full ⟨hbMi, hcMi, hca, hbc, hba, hMia⟩).2.2.2
            by_cases hMa : comp M a
            · have haG := compList_closed hMG haF hnoEa hnoFa hMa
              exact ⟨compList_closed haG hcF hnoEc hnoFc (Or.inr hca.1), haG⟩
            · have hMc : comp M c := by
                rcases inc_or_comp M c with h | h
                · exact h
                · exact False.elim (hboth ⟨(inc_or_comp M a).resolve_left hMa, h⟩)
              have hcG := compList_closed hMG hcF hnoEc hnoFc hMc
              exact ⟨hcG, compList_closed hcG haF hnoEa hnoFa (Or.inl hca.1)⟩
          have hMa_ss : ssub M a := by
            rcases hMcomp a hca_G.2 with h1 | h2
            · exact ⟨h1, fun heq => hMia.2 (heq ▸ hMMi.1)⟩
            · exact False.elim (hMia.2 (sub_trans h2 hMMi.1))
          have hcb_inc : inc M b := by
            constructor
            · intro hMb
              rcases sub_between_sInsert_eq hMb hbMi.1 with heq | heq
              · exact hbM heq
              · exact hMiF (heq ▸ hbF)
            · intro hbM'
              exact hba.1 (sub_trans hbM' hMa_ss.1)
          exact ⟨b, mk_out b hbF hcb_inc, hbMi, hcb_inc, i_true b hbMi hcb_inc⟩
  · -- Case 2: isN a b c Mi (a ⊂ c, b ⊂ c, b ⊂ Mi, a ⊥ b, a ⊥ Mi, c ⊥ Mi)
    have hnoE := isN_no_empty ⟨hab, hbc, hcMi, ha_b, haMi, hbc_inc⟩
    have hnoF := isN_no_full ⟨hab, hbc, hcMi, ha_b, haMi, hbc_inc⟩
    by_cases hbM : b = M
    · subst hbM
      exfalso
      have hcG := compList_closed hMG hcF hnoE.2.2.1 hnoF.2.2.1 (Or.inl hbc.1)
      have haG := compList_closed hcG haF hnoE.1 hnoF.1 (Or.inr hab.1)
      rcases hMcomp a haG with h1 | h2
      · exact ha_b.2 h1
      · exact ha_b.1 h2
    · by_cases hboth : inc M b ∧ inc M c
      · exact ⟨b, mk_out b hbF hboth.1, hcMi, hboth.1, i_true b hcMi hboth.1⟩
      · exfalso
        have habc_G : a ∈ G ∧ b ∈ G ∧ c ∈ G := by
          by_cases hMc : comp M c
          · have hcG := compList_closed hMG hcF hnoE.2.2.1 hnoF.2.2.1 hMc
            exact ⟨compList_closed hcG haF hnoE.1 hnoF.1 (Or.inr hab.1),
                   compList_closed hcG hbF hnoE.2.1 hnoF.2.1 (Or.inr hbc.1), hcG⟩
          · have hMb : comp M b := by
              rcases inc_or_comp M b with h | h
              · exact h
              · exact False.elim (hboth ⟨h, (inc_or_comp M c).resolve_left hMc⟩)
            have hbG := compList_closed hMG hbF hnoE.2.1 hnoF.2.1 hMb
            have hcG := compList_closed hbG hcF hnoE.2.2.1 hnoF.2.2.1 (Or.inl hbc.1)
            exact ⟨compList_closed hcG haF hnoE.1 hnoF.1 (Or.inr hab.1), hbG, hcG⟩
        have hMa_ss : ssub M a := by
          rcases hMcomp a habc_G.1 with h1 | h2
          · exact ⟨h1, fun heq => haMi.1 (heq ▸ hMMi.1)⟩
          · exact False.elim (haMi.1 (sub_trans h2 hMMi.1))
        have hbM_ss : ssub b M := by
          rcases hMcomp b habc_G.2.1 with h1 | h2
          · rcases sub_between_sInsert_eq h1 hcMi.1 with heq | heq
            · exact False.elim (hbM heq)
            · exact False.elim (hMiF (heq ▸ hbF))
          · exact ⟨h2, hbM⟩
        exact ha_b.2 (sub_trans hbM_ss.1 hMa_ss.1)

-- ============================================================================
-- Section 7: Upgraded Proposition 8 (witness edge lies strictly inside G)
-- ============================================================================

/-- Inductive invariant for the infinite-descent argument of Proposition 8,
    assuming no `i`-edge `(S, S ∪ {i})` has both endpoints in `G`. -/
def StepState {n : Nat} (F G : List (SetN n)) (M : SetN n) (i : Fin n)
    (A B : SetN n) : Prop :=
  A ∈ G ∧ B ∈ G ∧ ssub B A ∧ A i = true ∧ B i = false ∧
  ssub M A ∧ ssub (sInsert M i) A ∧
  (¬ isMinN F (sInsert B i)) ∧
  (∃ D ∈ F, ssub (sInsert M i) D ∧ ssub D (sInsert B i)) ∧
  (∀ T ∈ F, sub B T → sub T A → T = B ∨ T = A) ∧
  (∀ T' ∈ F, ssub B T' → sub A T') ∧
  (¬ isMinN F (sErase A i))

/-- Helper: given `S ∈ G` and `i` with `S i = false`, `S ∪ {i} ⊆ A ∈ G`,
    if no `i`-edge lies in `G`, then `S ∪ {i} ∉ F`. -/
theorem insert_not_mem_of_no_edge {n : Nat} {F : List (SetN n)} {X0 A S : SetN n} {i : Fin n}
    (hno : ∀ W ∈ compList F X0, W i = false → sInsert W i ∉ compList F X0)
    (hSG : S ∈ compList F X0) (hSi : S i = false)
    (hAG : A ∈ compList F X0) (hsub : sub (sInsert S i) A) :
    sInsert S i ∉ F := by
  intro hF
  have hneE : sInsert S i ≠ sEmpty n := ne_empty_of_true (sInsert_self_true S i)
  have hneF : sInsert S i ≠ sFull n := fun heq =>
    compList_ne_full hAG (sub_antisymm (sub_full A) (heq ▸ hsub))
  have hG : sInsert S i ∈ compList F X0 :=
    compList_closed hSG hF hneE hneF (Or.inl (sub_sInsert_self S i))
  exact hno S hSG hSi hG

/-- Helper: given `A ∈ G` and `i` with `A i = true`, `M ⊆ A \ {i}` with `M ∈ G`,
    if no `i`-edge lies in `G`, then `A \ {i} ∉ F`. -/
theorem erase_not_mem_of_no_edge {n : Nat} {F : List (SetN n)} {X0 M A : SetN n} {i : Fin n}
    (hno : ∀ W ∈ compList F X0, W i = false → sInsert W i ∉ compList F X0)
    (hMG : M ∈ compList F X0) (hAG : A ∈ compList F X0) (hAi : A i = true)
    (hsub : sub M (sErase A i)) :
    sErase A i ∉ F := by
  intro hF
  have hneE : sErase A i ≠ sEmpty n := fun heq =>
    compList_ne_empty hMG (sub_antisymm (heq ▸ hsub) (sub_empty M))
  have hneF : sErase A i ≠ sFull n := ne_full_of_false (sErase_self_false A i)
  have hG : sErase A i ∈ compList F X0 :=
    compList_closed hAG hF hneE hneF (Or.inr (sErase_sub_self A i))
  have hres := hno (sErase A i) hG (sErase_self_false A i)
  rw [sInsert_erase hAi] at hres
  exact hres hAG

/-- Helper: finite-set maximizer over a predicate on `F`. -/
theorem exists_max_card {n : Nat} (F : List (SetN n)) (P : SetN n → Prop)
    (hex : ∃ X ∈ F, P X) :
    ∃ X ∈ F, P X ∧ ∀ Y ∈ F, P Y → sCard Y ≤ sCard X := by
  have aux : ∀ k : Nat, ∀ X ∈ F, P X → n - sCard X ≤ k →
      ∃ Z ∈ F, P Z ∧ ∀ Y ∈ F, P Y → sCard Y ≤ sCard Z := by
    intro k
    induction k with
    | zero =>
      intro X hXF hPX hk
      refine ⟨X, hXF, hPX, ?_⟩
      intro Y _ _
      have hY : sCard Y ≤ n := by
        have := sCard_mono (sub_full Y); rw [sCard_full] at this; exact this
      omega
    | succ k ih =>
      intro X hXF hPX hk
      by_cases hgt : ∃ Y ∈ F, P Y ∧ sCard X < sCard Y
      · obtain ⟨Y, hYF, hPY, hlt⟩ := hgt
        exact ih Y hYF hPY (by omega)
      · refine ⟨X, hXF, hPX, ?_⟩
        intro Y hYF hPY
        by_cases hlt : sCard X < sCard Y
        · exact False.elim (hgt ⟨Y, hYF, hPY, hlt⟩)
        · omega
  obtain ⟨X, hXF, hPX⟩ := hex
  exact aux (n - sCard X) X hXF hPX (Nat.le_refl _)

/-- Helper: finite-set minimizer over a predicate on `F`. -/
theorem exists_min_card {n : Nat} (F : List (SetN n)) (P : SetN n → Prop)
    (hex : ∃ X ∈ F, P X) :
    ∃ X ∈ F, P X ∧ ∀ Y ∈ F, P Y → sCard X ≤ sCard Y := by
  have aux : ∀ k : Nat, ∀ X ∈ F, P X → sCard X ≤ k →
      ∃ Z ∈ F, P Z ∧ ∀ Y ∈ F, P Y → sCard Z ≤ sCard Y := by
    intro k
    induction k with
    | zero =>
      intro X hXF hPX hk
      exact ⟨X, hXF, hPX, fun _ _ _ => by omega⟩
    | succ k ih =>
      intro X hXF hPX hk
      by_cases hlt : ∃ Y ∈ F, P Y ∧ sCard Y < sCard X
      · obtain ⟨Y, hYF, hPY, hlt'⟩ := hlt
        exact ih Y hYF hPY (by omega)
      · refine ⟨X, hXF, hPX, ?_⟩
        intro Y hYF hPY
        by_cases hlt' : sCard Y < sCard X
        · exact False.elim (hlt ⟨Y, hYF, hPY, hlt'⟩)
        · omega
  obtain ⟨X, hXF, hPX⟩ := hex
  exact aux (sCard X) X hXF hPX (Nat.le_refl _)

/-- Base step of Proposition 8: if `M ∪ {i} ≠ [n]`, `M ∪ {i}` is not maximal in
    any N of `F ∪ {M ∪ {i}}`, and no `i`-edge lies in `G`, then there exists a
    pair `(A, B)` satisfying `StepState F G M i A B`. -/
theorem base_gives_StepState {n : Nat} {F : List (SetN n)} (hs : isNSaturated F)
    {X0 M : SetN n} (hMG : M ∈ compList F X0)
    (hMcomp : ∀ W ∈ compList F X0, comp M W)
    {i : Fin n} (hMi : M i = false) (hMi_neF : sInsert M i ≠ sFull n)
    (hnotmax : ¬ (sInsert M i ∉ F ∧ isMaxN F (sInsert M i)))
    (hno : ∀ W ∈ compList F X0, W i = false → sInsert W i ∉ compList F X0) :
    ∃ A B, StepState F (compList F X0) M i A B := by
  let G := compList F X0
  let Mi := sInsert M i
  have hMMi : ssub M Mi := ssub_sInsert hMi
  have hMiF : Mi ∉ F := by
    intro hF
    have hneE : Mi ≠ sEmpty n := ne_empty_of_true (sInsert_self_true M i)
    have hG : Mi ∈ G := compList_closed hMG hF hneE hMi_neF (Or.inl hMMi.1)
    exact hno M hMG hMi hG
  have hMi_min : isMinN F Mi := by
    rcases sat_gives_role hs hMiF with hmin | hmax
    · exact hmin
    · exact False.elim (hnotmax ⟨hMiF, hmax⟩)
  -- Predicate for candidate other minimal element B in an N with Mi minimal
  let P_B : SetN n → Prop := fun B =>
    ∃ A C, A ∈ F ∧ C ∈ F ∧ (isN Mi B A C ∨ isN B Mi A C)
  have hPB_ex : ∃ B ∈ F, P_B B := by
    rcases hMi_min with ⟨B, A, C, hBF, hAF, hCF, hn⟩ | ⟨B, A, C, hBF, hAF, hCF, hn⟩
    · exact ⟨B, hBF, A, C, hAF, hCF, Or.inl hn⟩
    · exact ⟨B, hBF, A, C, hAF, hCF, Or.inr hn⟩
  obtain ⟨B, hBF, hPB, hBmax⟩ := exists_max_card F P_B hPB_ex
  let P_A : SetN n → Prop := fun A =>
    ∃ C, C ∈ F ∧ (isN Mi B A C ∨ isN B Mi A C)
  have hPA_ex : ∃ A ∈ F, P_A A := by
    obtain ⟨A, C, hAF, hCF, hn⟩ := hPB
    exact ⟨A, hAF, C, hCF, hn⟩
  obtain ⟨A, hAF, hPA, hAmin⟩ := exists_min_card F P_A hPA_ex
  obtain ⟨C, hCF, hN⟩ := hPA
  -- Deduce A, B, C ∈ G, M ⊂ B, i ∈ A, i ∉ B
  have hnoE : A ≠ sEmpty n ∧ B ≠ sEmpty n ∧ C ≠ sEmpty n := by
    rcases hN with hn | hn
    · exact ⟨(isN_no_empty hn).2.2.1, (isN_no_empty hn).2.1, (isN_no_empty hn).2.2.2⟩
    · exact ⟨(isN_no_empty hn).2.2.1, (isN_no_empty hn).1, (isN_no_empty hn).2.2.2⟩
  have hnoF : A ≠ sFull n ∧ B ≠ sFull n ∧ C ≠ sFull n := by
    rcases hN with hn | hn
    · exact ⟨(isN_no_full hn).2.2.1, (isN_no_full hn).2.1, (isN_no_full hn).2.2.2⟩
    · exact ⟨(isN_no_full hn).2.2.1, (isN_no_full hn).1, (isN_no_full hn).2.2.2⟩
  have hMiA : ssub Mi A := by rcases hN with hn | hn; exact hn.1; exact hn.2.1
  have hBA : ssub B A := by rcases hN with hn | hn; exact hn.2.1; exact hn.1
  have hMi_inc_B : inc Mi B := by rcases hN with hn | hn; exact hn.2.2.2.1; exact inc_symm hn.2.2.2.1
  have hAC : inc A C := by rcases hN with hn | hn; exact hn.2.2.2.2.2; exact hn.2.2.2.2.2
  have hAG : A ∈ G := compList_closed hMG hAF hnoE.1 hnoF.1 (Or.inl (sub_trans hMMi.1 hMiA.1))
  have hBG : B ∈ G := compList_closed hAG hBF hnoE.2.1 hnoF.2.1 (Or.inr hBA.1)
  have hCG : C ∈ G := by
    rcases hN with hn | hn
    · exact compList_closed hBG hCF hnoE.2.2 hnoF.2.2 (Or.inl hn.2.2.1.1)
    · exact compList_closed hMG hCF hnoE.2.2 hnoF.2.2 (Or.inl (sub_trans hMMi.1 hn.2.2.1.1))
  have hMB : ssub M B := by
    rcases hMcomp B hBG with h1 | h2
    · exact ⟨h1, fun heq => hMi_inc_B.2 (heq ▸ hMMi.1)⟩
    · exact False.elim (hMi_inc_B.2 (sub_trans h2 hMMi.1))
  have hBi : B i = false := by
    cases h : B i
    · rfl
    · exact False.elim (hMi_inc_B.1 (sInsert_sub_iff.mpr ⟨hMB.1, h⟩))
  have hAi : A i = true := hMiA.1 i (sInsert_self_true M i)
  have hBi_sub_A : sub (sInsert B i) A := sInsert_sub_iff.mpr ⟨hBA.1, hAi⟩
  have hBiF : sInsert B i ∉ F := insert_not_mem_of_no_edge hno hBG hBi hAG hBi_sub_A
  -- Claim A: B ∪ {i} cannot be minimal in any N of F ∪ {B ∪ {i}}
  have hClaimA : ¬ isMinN F (sInsert B i) := by
    intro hmin
    rcases simplified_min hs hBF (ssub_sInsert hBi) hmin with
      ⟨Z, X, Y, hZF, hXF, hYF, hN', hBZ⟩ | ⟨Z, X, Y, hZF, hXF, hYF, hN', hBZ⟩
    · have hZi : Z i = false := by
        cases h : Z i
        · rfl
        · exact False.elim (hN'.2.2.2.1.1 (sInsert_sub_iff.mpr ⟨hBZ.1, h⟩))
      have hMiZ : inc Mi Z := inc_sInsert_of_ssub_false (ssub_trans hMB hBZ) hZi
      have hMiX : ssub Mi X := ssub_of_sub_of_ssub
        (sInsert_sub_iff.mpr ⟨sub_trans hMB.1 (sub_sInsert_self B i), sInsert_self_true B i⟩) hN'.1
      have hMiY : inc Mi Y :=
        ⟨fun h => by
           have hYi : Y i = true := h i (sInsert_self_true M i)
           exact hN'.2.2.2.2.1.1 (sInsert_sub_iff.mpr ⟨sub_trans hBZ.1 hN'.2.2.1.1, hYi⟩),
         fun h => hMiZ.2 (sub_trans hN'.2.2.1.1 h)⟩
      have hPBZ : P_B Z := ⟨X, Y, hXF, hYF, Or.inl ⟨hMiX, hN'.2.1, hN'.2.2.1, hMiZ, hMiY, hN'.2.2.2.2.2⟩⟩
      have hle := hBmax Z hZF hPBZ
      have hlt := sCard_lt_of_ssub hBZ
      omega
    · have hZi : Z i = false := by
        cases h : Z i
        · rfl
        · exact False.elim (hN'.2.2.2.1.2 (sInsert_sub_iff.mpr ⟨hBZ.1, h⟩))
      have hMi_sub_Bi : sub Mi (sInsert B i) :=
        sInsert_sub_iff.mpr ⟨sub_trans hMB.1 (sub_sInsert_self B i), sInsert_self_true B i⟩
      have hMiX : ssub Mi X := ssub_of_sub_of_ssub hMi_sub_Bi hN'.2.1
      have hMiY : ssub Mi Y := ssub_of_sub_of_ssub hMi_sub_Bi hN'.2.2.1
      have hMiZ : inc Mi Z := inc_sInsert_of_ssub_false (ssub_trans hMB hBZ) hZi
      have hPBZ : P_B Z := ⟨X, Y, hXF, hYF, Or.inr ⟨hN'.1, hMiX, hMiY, inc_symm hMiZ, hN'.2.2.2.2.1, hN'.2.2.2.2.2⟩⟩
      have hle := hBmax Z hZF hPBZ
      have hlt := sCard_lt_of_ssub hBZ
      omega
  -- Claim B: ∃ D ∈ F, M ∪ {i} ⊂ D ⊂ B ∪ {i}
  have hBi_max : isMaxN F (sInsert B i) := by
    rcases sat_gives_role hs hBiF with hmin | hmax
    · exact False.elim (hClaimA hmin)
    · exact hmax
  have hClaimB : ∃ D ∈ F, ssub Mi D ∧ ssub D (sInsert B i) := by
    rcases hBi_max with ⟨Y, Z, X, hYF, hZF, hXF, hYBi, hZBi, hZX, hYZ, hYX, hBiX⟩ |
                        ⟨Y, Z, X, hYF, hZF, hXF, hYX, hZX, hZBi, hYZ, hYBi, hXBi⟩
    · -- Case (i): isN Y Z (B ∪ {i}) X
      have hDi : ∃ D, (D = Y ∨ D = Z) ∧ D i = true := by
        by_cases hYi : Y i = true
        · exact ⟨Y, Or.inl rfl, hYi⟩
        · by_cases hZi : Z i = true
          · exact ⟨Z, Or.inr rfl, hZi⟩
          · exfalso
            have hYf : Y i = false := by cases h : Y i <;> simp_all
            have hZf : Z i = false := by cases h : Z i <;> simp_all
            have hYB : sub Y B := sub_sInsert_of_false hYBi.1 hYf
            have hZB : sub Z B := sub_sInsert_of_false hZBi.1 hZf
            have hYneB : Y ≠ B := fun heq => hYZ.2 (heq ▸ hZB)
            have hZneB : Z ≠ B := fun heq => hYX.1 (sub_trans hYB (heq ▸ hZX.1))
            have hXB : inc B X :=
              ⟨fun h => hYX.1 (sub_trans hYB h),
               fun h => hBiX.2 (sub_trans h (sub_sInsert_self B i))⟩
            exact not_isN_of_free hs.2.1 hYF hZF hBF hXF
              ⟨⟨hYB, hYneB⟩, ⟨hZB, hZneB⟩, hZX, hYZ, hYX, hXB⟩
      obtain ⟨D, hDYZ, hDi⟩ := hDi
      have ⟨hDF, hDBi⟩ : D ∈ F ∧ ssub D (sInsert B i) := by
        rcases hDYZ with rfl | rfl; exact ⟨hYF, hYBi⟩; exact ⟨hZF, hZBi⟩
      have hDG : D ∈ G := compList_closed hAG hDF
        (ne_empty_of_true hDi) (fun heq => compList_ne_full hAG (sub_antisymm (sub_full A) (heq ▸ sub_trans hDBi.1 hBi_sub_A)))
        (Or.inr (sub_trans hDBi.1 hBi_sub_A))
      have hMD : ssub M D := by
        rcases hMcomp D hDG with h1 | h2
        · exact ⟨h1, fun heq => by rw [← heq, hMi] at hDi; cases hDi⟩
        · exfalso; have := h2 i hDi; rw [hMi] at this; cases this
      exact ⟨D, hDF, ⟨sInsert_sub_iff.mpr ⟨hMD.1, hDi⟩, fun heq => hMiF (heq ▸ hDF)⟩, hDBi⟩
    · -- Case (ii): isN Y Z X (B ∪ {i}) -> apply simplified_max so X ⊂ A
      have hBi_ss_A : ssub (sInsert B i) A := ⟨hBi_sub_A, fun heq => hBiF (heq ▸ hAF)⟩
      have hsim := simplified_max hs hAF hBi_ss_A (Or.inr ⟨Y, Z, X, hYF, hZF, hXF, hYX, hZX, hZBi, hYZ, hYBi, hXBi⟩)
      rcases hsim with ⟨Y1, Z1, X1, hY1F, hZ1F, hX1F, hN1, _⟩ |
                       ⟨Y1, Z1, X1, hY1F, hZ1F, hX1F, hN1, hX1A⟩
      · -- Reduced to Case (i)!
        rcases hN1 with ⟨hY1Bi, hZ1Bi, hZ1X1, hY1Z1, hY1X1, hBiX1⟩
        have hDi : ∃ D, (D = Y1 ∨ D = Z1) ∧ D i = true := by
          by_cases hYi : Y1 i = true
          · exact ⟨Y1, Or.inl rfl, hYi⟩
          · by_cases hZi : Z1 i = true
            · exact ⟨Z1, Or.inr rfl, hZi⟩
            · exfalso
              have hYf : Y1 i = false := by cases h : Y1 i <;> simp_all
              have hZf : Z1 i = false := by cases h : Z1 i <;> simp_all
              have hYB : sub Y1 B := sub_sInsert_of_false hY1Bi.1 hYf
              have hZB : sub Z1 B := sub_sInsert_of_false hZ1Bi.1 hZf
              have hYneB : Y1 ≠ B := fun heq => hY1Z1.2 (heq ▸ hZB)
              have hZneB : Z1 ≠ B := fun heq => hY1X1.1 (sub_trans hYB (heq ▸ hZ1X1.1))
              have hXB : inc B X1 :=
                ⟨fun h => hY1X1.1 (sub_trans hYB h),
                 fun h => hBiX1.2 (sub_trans h (sub_sInsert_self B i))⟩
              exact not_isN_of_free hs.2.1 hY1F hZ1F hBF hX1F
                ⟨⟨hYB, hYneB⟩, ⟨hZB, hZneB⟩, hZ1X1, hY1Z1, hY1X1, hXB⟩
        obtain ⟨D, hDYZ, hDi⟩ := hDi
        have ⟨hDF, hDBi⟩ : D ∈ F ∧ ssub D (sInsert B i) := by
          rcases hDYZ with rfl | rfl; exact ⟨hY1F, hY1Bi⟩; exact ⟨hZ1F, hZ1Bi⟩
        have hDG : D ∈ G := compList_closed hAG hDF
          (ne_empty_of_true hDi) (fun heq => compList_ne_full hAG (sub_antisymm (sub_full A) (heq ▸ sub_trans hDBi.1 hBi_sub_A)))
          (Or.inr (sub_trans hDBi.1 hBi_sub_A))
        have hMD : ssub M D := by
          rcases hMcomp D hDG with h1 | h2
          · exact ⟨h1, fun heq => by rw [← heq, hMi] at hDi; cases hDi⟩
          · exfalso; have := h2 i hDi; rw [hMi] at this; cases this
        exact ⟨D, hDF, ⟨sInsert_sub_iff.mpr ⟨hMD.1, hDi⟩, fun heq => hMiF (heq ▸ hDF)⟩, hDBi⟩
      · -- Case (ii) with X1 ⊂ A
        rcases hN1 with ⟨hY1X1, hZ1X1, hZ1Bi, hY1Z1, hY1Bi, hX1Bi⟩
        have hZ1i : Z1 i = true := by
          by_cases hZi : Z1 i = true
          · exact hZi
          · exfalso
            have hZf : Z1 i = false := by cases h : Z1 i <;> simp_all
            have hZ1B : sub Z1 B := sub_sInsert_of_false hZ1Bi.1 hZf
            have hY1B : inc Y1 B :=
              ⟨fun h => hY1Bi.1 (sub_trans h (sub_sInsert_self B i)),
               fun h => hY1Z1.2 (sub_trans hZ1B h)⟩
            have hBX1 : ssub B X1 := by
              rcases trichotomy B X1 with heq | hlt | hgt | hinc
              · exfalso; subst heq; exact hY1B.1 hY1X1.1
              · exact hlt
              · exact False.elim (hY1B.1 (sub_trans hY1X1.1 hgt.1))
              · exfalso
                exact not_isN_of_free hs.2.1 hY1F hZ1F hX1F hBF
                  ⟨hY1X1, hZ1X1, ⟨hZ1B, fun heq => hinc.1 (heq ▸ hZ1X1.1)⟩, hY1Z1, hY1B, inc_symm hinc⟩
            have hX1i : X1 i = false := by
              cases h : X1 i
              · rfl
              · exact False.elim (hX1Bi.2 (sInsert_sub_iff.mpr ⟨hBX1.1, h⟩))
            have hX1_inc_Mi : inc Mi X1 := inc_sInsert_of_ssub_false (ssub_trans hMB hBX1) hX1i
            have hY1G : Y1 ∈ G := compList_closed hAG hY1F
              (isN_no_empty ⟨hY1X1, hZ1X1, hZ1Bi, hY1Z1, hY1Bi, hX1Bi⟩).1
              (isN_no_full ⟨hY1X1, hZ1X1, hZ1Bi, hY1Z1, hY1Bi, hX1Bi⟩).1
              (Or.inr (sub_trans hY1X1.1 hX1A.1))
            have hMY1 : ssub M Y1 := by
              rcases hMcomp Y1 hY1G with h1 | h2
              · exact ⟨h1, fun heq => hY1Bi.1 (heq ▸ sub_trans hMB.1 (sub_sInsert_self B i))⟩
              · exact False.elim (hY1Bi.1 (sub_trans h2 (sub_trans hMB.1 (sub_sInsert_self B i))))
            rcases hN with hn1 | hn2
            · -- Subcase (1): isN Mi B A C
              have hY1C : sub Y1 C := by
                rcases trichotomy Y1 C with heq | hlt | hgt | hinc
                · exact heq ▸ sub_refl Y1
                · exact hlt.1
                · exact False.elim (hAC.2 (sub_trans hgt.1 (sub_trans hY1X1.1 hX1A.1)))
                · exfalso
                  exact not_isN_of_free hs.2.1 hY1F hBF hAF hCF
                    ⟨ssub_trans hY1X1 hX1A, hBA, hn1.2.2.1, hY1B, hinc, hAC⟩
              obtain ⟨M', hM'F, hY1M', hBM', hM'A, hM'C⟩ :=
                butterfly_midpoint hs hY1F hBF hAF hCF (sub_trans hY1X1.1 hX1A.1) hY1C hBA.1 hn1.2.2.1.1
              have hCi : C i = false := by
                cases h : C i
                · rfl
                · exact False.elim (hn1.2.2.2.2.1.1 (sInsert_sub_iff.mpr ⟨sub_trans hMB.1 hn1.2.2.1.1, h⟩))
              have hM'i : M' i = false := by
                cases h : M' i
                · rfl
                · have := hM'C i h; rw [hCi] at this; cases this
              have hBM'_ss : ssub B M' := ⟨hBM', fun heq => hY1B.1 (heq ▸ hY1M')⟩
              have hMi_inc_M' : inc Mi M' := inc_sInsert_of_ssub_false (ssub_trans hMB hBM'_ss) hM'i
              have hM'A_ss : ssub M' A := ⟨hM'A, fun heq => hAC.1 (heq ▸ hM'C)⟩
              have hM'C_ss : ssub M' C := ⟨hM'C, fun heq => hAC.2 (heq ▸ hM'A)⟩
              have hPBM' : P_B M' := ⟨A, C, hAF, hCF, Or.inl ⟨hMiA, hM'A_ss, hM'C_ss, hMi_inc_M', hn1.2.2.2.2.1, hAC⟩⟩
              have hle := hBmax M' hM'F hPBM'
              have hlt := sCard_lt_of_ssub hBM'_ss
              omega
            · -- Subcase (2): isN B Mi A C
              have hCi : C i = true := hn2.2.2.1.1 i (sInsert_self_true M i)
              have hX1C : inc X1 C := by
                constructor
                · intro h; exact hn2.2.2.2.2.1.1 (sub_trans hBX1.1 h)
                · intro h; have := h i hCi; rw [hX1i] at this; cases this
              have hPBX1 : P_B X1 := ⟨A, C, hAF, hCF, Or.inr ⟨hX1A, hMiA, hn2.2.2.1, inc_symm hX1_inc_Mi, hX1C, hAC⟩⟩
              have hle := hBmax X1 hX1F hPBX1
              have hlt := sCard_lt_of_ssub hBX1
              omega
        have hZ1G : Z1 ∈ G := compList_closed hAG hZ1F (ne_empty_of_true hZ1i)
          (fun heq => compList_ne_full hAG (sub_antisymm (sub_full A) (heq ▸ sub_trans hZ1Bi.1 hBi_sub_A)))
          (Or.inr (sub_trans hZ1Bi.1 hBi_sub_A))
        have hMZ1 : ssub M Z1 := by
          rcases hMcomp Z1 hZ1G with h1 | h2
          · exact ⟨h1, fun heq => by rw [← heq, hMi] at hZ1i; cases hZ1i⟩
          · exfalso; have := h2 i hZ1i; rw [hMi] at this; cases this
        exact ⟨Z1, hZ1F, ⟨sInsert_sub_iff.mpr ⟨hMZ1.1, hZ1i⟩, fun heq => hMiF (heq ▸ hZ1F)⟩, hZ1Bi⟩
  obtain ⟨D, hDF, hMiD, hDBi⟩ := hClaimB
  have hDi : D i = true := hMiD.1 i (sInsert_self_true M i)
  have hDA : ssub D A := ssub_of_ssub_of_sub hDBi hBi_sub_A
  have hBD : inc B D :=
    ⟨fun h => hDBi.2 (sub_antisymm hDBi.1 (sInsert_sub_iff.mpr ⟨h, hDi⟩)),
     fun h => by have := h i hDi; rw [hBi] at this; cases this⟩
  -- Eliminate Case (1) of hN: must have isN B Mi A C
  have hN2 : isN B Mi A C := by
    rcases hN with hn1 | hn2
    · exfalso
      have hCi : C i = false := by
        cases h : C i
        · rfl
        · exact False.elim (hn1.2.2.2.2.1.1 (sInsert_sub_iff.mpr ⟨sub_trans hMB.1 hn1.2.2.1.1, h⟩))
      have hDC : inc D C := by
        constructor
        · intro h; have := h i hDi; rw [hCi] at this; cases this
        · intro h; exact hAC.2 (sub_trans h hDA.1)
      exact not_isN_of_free hs.2.1 hDF hBF hAF hCF ⟨hDA, hBA, hn1.2.2.1, inc_symm hBD, hDC, hAC⟩
    · exact hn2
  -- Claim C: no T strictly between B and A, and B ⊂ T' => A ⊆ T'
  have hClaimC1 : ∀ T ∈ F, sub B T → sub T A → T = B ∨ T = A := by
    intro T hTF hBT hTA
    by_cases heqB : T = B
    · exact Or.inl heqB
    · by_cases heqA : T = A
      · exact Or.inr heqA
      · exfalso
        have hBT_ss : ssub B T := ⟨hBT, fun h => heqB h.symm⟩
        have hTA_ss : ssub T A := ⟨hTA, heqA⟩
        have hTC : inc T C :=
          ⟨fun h => hN2.2.2.2.2.1.1 (sub_trans hBT h),
           fun h => hAC.2 (sub_trans h hTA)⟩
        cases hTi : T i
        · have hMiT : inc Mi T := inc_sInsert_of_ssub_false (ssub_trans hMB hBT_ss) hTi
          have hPBT : P_B T := ⟨A, C, hAF, hCF, Or.inr ⟨hTA_ss, hMiA, hN2.2.2.1, inc_symm hMiT, hTC, hAC⟩⟩
          have hle := hBmax T hTF hPBT
          have hlt := sCard_lt_of_ssub hBT_ss
          omega
        · have hMiT : ssub Mi T := ⟨sInsert_sub_iff.mpr ⟨sub_trans hMB.1 hBT, hTi⟩, fun h => hMiF (h ▸ hTF)⟩
          have hMiB : inc B Mi := inc_symm (inc_sInsert_of_ssub_false hMB hBi)
          have hPAT : P_A T := ⟨C, hCF, Or.inr ⟨hBT_ss, hMiT, hN2.2.2.1, hMiB, hN2.2.2.2.2.1, hTC⟩⟩
          have hle := hAmin T hTF hPAT
          have hlt := sCard_lt_of_ssub hTA_ss
          omega
  have hClaimC2 : ∀ T' ∈ F, ssub B T' → sub A T' := by
    intro T' hT'F hBT'
    by_cases hAT' : sub A T'
    · exact hAT'
    · exfalso
      have hT'A : ¬ sub T' A := fun h => by
        rcases hClaimC1 T' hT'F hBT'.1 h with heq | heq
        · exact hBT'.2 heq.symm
        · exact hAT' (heq ▸ sub_refl A)
      have hDT' : sub D T' := by
        rcases trichotomy D T' with heq | hlt | hgt | hinc
        · exact heq ▸ sub_refl D
        · exact hlt.1
        · exact False.elim (hBD.1 (sub_trans hBT'.1 hgt.1))
        · exfalso
          exact not_isN_of_free hs.2.1 hDF hBF hAF hT'F
            ⟨hDA, hBA, hBT', inc_symm hBD, hinc, ⟨hAT', hT'A⟩⟩
      obtain ⟨M', hM'F, hBM', hDM', hM'A, hM'T'⟩ :=
        butterfly_midpoint hs hBF hDF hAF hT'F hBA.1 hBT'.1 hDA.1 hDT'
      rcases hClaimC1 M' hM'F hBM' hM'A with heq | heq
      · exact hBD.2 (heq ▸ hDM')
      · exact hAT' (heq ▸ hM'T')
  -- Claim D: A \ {i} cannot be minimal in any N of F ∪ {A \ {i}}
  have hM_sub_Ae : sub M (sErase A i) := sub_sErase_iff.mpr ⟨sub_trans hMB.1 hBA.1, hMi⟩
  have hB_ss_Ae : ssub B (sErase A i) :=
    ⟨sub_sErase_iff.mpr ⟨hBA.1, hBi⟩, fun heq =>
      hBiF (by rw [heq, sInsert_erase hAi]; exact hAF)⟩
  have hClaimD : ¬ isMinN F (sErase A i) := by
    intro hmin
    rcases simplified_min hs hBF hB_ss_Ae hmin with
      ⟨Z, _, _, hZF, _, _, hN', hBZ⟩ | ⟨Z, _, _, hZF, _, _, hN', hBZ⟩
    · have hAZ := hClaimC2 Z hZF hBZ
      exact hN'.2.2.2.1.1 (sub_trans (sErase_sub_self A i) hAZ)
    · have hAZ := hClaimC2 Z hZF hBZ
      exact hN'.2.2.2.1.2 (sub_trans (sErase_sub_self A i) hAZ)
  exact ⟨A, B, hAG, hBG, hBA, hAi, hBi, ssub_trans hMB hBA, hMiA, hClaimA,
    ⟨D, hDF, hMiD, hDBi⟩, hClaimC1, hClaimC2, hClaimD⟩

/-- Inductive step of Proposition 8: from `StepState F G M i A B`, construct
    `(A', B')` with `A' ⊂ A` and `StepState F G M i A' B'`. -/
theorem step_decreases {n : Nat} {F : List (SetN n)} (hs : isNSaturated F)
    {X0 M : SetN n} (hMG : M ∈ compList F X0)
    (hMcomp : ∀ W ∈ compList F X0, comp M W)
    {i : Fin n} (hMi : M i = false)
    (hno : ∀ W ∈ compList F X0, W i = false → sInsert W i ∉ compList F X0)
    {A B : SetN n} (hst : StepState F (compList F X0) M i A B) :
    ∃ A' B', ssub A' A ∧ StepState F (compList F X0) M i A' B' := by
  let G := compList F X0
  let Mi := sInsert M i
  let Ae := sErase A i
  rcases hst with ⟨hAG, hBG, hBA, hAi, hBi, hMA, hMiA, _, ⟨D, hDF, hMiD, hDBi⟩, hC1, hC2, hnotminAe⟩
  have hAF := compList_mem_F hAG
  have hBF := compList_mem_F hBG
  have hM_sub_Ae : sub M Ae := sub_sErase_iff.mpr ⟨hMA.1, hMi⟩
  have hAeF : Ae ∉ F := erase_not_mem_of_no_edge hno hMG hAG hAi hM_sub_Ae
  have hAe_max : isMaxN F Ae := by
    rcases sat_gives_role hs hAeF with hmin | hmax
    · exact False.elim (hnotminAe hmin)
    · exact hmax
  -- Candidate predicates for B' (max card) and A' (min card) in N with Ae maximal
  let Q_B : SetN n → Prop := fun B' =>
    ∃ A' K, A' ∈ F ∧ K ∈ F ∧ (isN K B' Ae A' ∨ isN K B' A' Ae)
  have hQB_ex : ∃ B' ∈ F, Q_B B' := by
    rcases hAe_max with ⟨K, B', A', hKF, hB'F, hA'F, hn⟩ | ⟨K, B', A', hKF, hB'F, hA'F, hn⟩
    · exact ⟨B', hB'F, A', K, hA'F, hKF, Or.inl hn⟩
    · exact ⟨B', hB'F, A', K, hA'F, hKF, Or.inr hn⟩
  obtain ⟨B', hB'F, hQB, hB'max⟩ := exists_max_card F Q_B hQB_ex
  let Q_A : SetN n → Prop := fun A' =>
    ∃ K, K ∈ F ∧ (isN K B' Ae A' ∨ isN K B' A' Ae)
  have hQA_ex : ∃ A' ∈ F, Q_A A' := by
    obtain ⟨A', K, hA'F, hKF, hn⟩ := hQB
    exact ⟨A', hA'F, K, hKF, hn⟩
  obtain ⟨A', hA'F, hQA, hA'min⟩ := exists_min_card F Q_A hQA_ex
  obtain ⟨K, hKF, hN'⟩ := hQA
  -- Common facts from hN'
  have hB'Ae : ssub B' Ae := by rcases hN' with hn | hn; exact hn.2.1; exact hn.2.2.1
  have hB'A' : ssub B' A' := by rcases hN' with hn | hn; exact hn.2.2.1; exact hn.2.1
  have hAe_inc_A' : inc Ae A' := by rcases hN' with hn | hn; exact hn.2.2.2.2.2; exact inc_symm hn.2.2.2.2.2
  -- Wait: write Claim 1 cleanly by casing on hN' directly!
  have hClaim1 : ssub A' A ∧ inc A' B ∧ (inc B' B ∨ ssub B' B) ∧ A' i = true ∧ B' i = false := by
    have hB'i : B' i = false := (sub_sErase_iff.mp hB'Ae.1).2
    have hA'A : ssub A' A := by
      rcases hN' with hn1 | hn2
      · -- (1.1): isN K B' Ae A' (K ⊂ Ae, B' ⊂ Ae, B' ⊂ A', K ⊥ B', K ⊥ A', Ae ⊥ A')
        rcases trichotomy A' A with heq | hlt | hgt | hinc
        · exfalso; subst heq; exact hn1.2.2.2.2.2.1 (sErase_sub_self A' i)
        · exact hlt
        · exact False.elim (hn1.2.2.2.2.2.1 (sub_trans (sErase_sub_self A i) hgt.1))
        · exfalso
          exact not_isN_of_free hs.2.1 hKF hB'F hAF hA'F
            ⟨ssub_trans hn1.1 (ssub_sErase hAi),
             ssub_trans hn1.2.1 (ssub_sErase hAi),
             hn1.2.2.1, hn1.2.2.2.1, hn1.2.2.2.2.1, inc_symm hinc⟩
      · -- (1.2): isN K B' A' Ae (K ⊂ A', B' ⊂ A', B' ⊂ Ae, K ⊥ B', K ⊥ Ae, A' ⊥ Ae)
        rcases trichotomy A' A with heq | hlt | hgt | hinc
        · exfalso; subst heq; exact hn2.2.2.2.2.2.2 (sErase_sub_self A' i)
        · exact hlt
        · exact False.elim (hn2.2.2.2.2.2.2 (sub_trans (sErase_sub_self A i) hgt.1))
        · exfalso
          have hKA : ssub K A := by
            rcases trichotomy K A with heq | hlt | hgt | hincK
            · exfalso; subst heq; exact hn2.2.2.2.2.1.2 (sErase_sub_self K i)
            · exact hlt
            · exact False.elim (hn2.2.2.2.2.1.2 (sub_trans (sErase_sub_self A i) hgt.1))
            · exfalso
              exact not_isN_of_free hs.2.1 hKF hB'F hA'F hAF
                ⟨hn2.1, hn2.2.1, ssub_trans hn2.2.2.1 (ssub_sErase hAi),
                 hn2.2.2.2.1, hincK, hinc⟩
          obtain ⟨M', hM'F, hKM', hB'M', hM'A', hM'A⟩ :=
            butterfly_midpoint hs hKF hB'F hA'F hAF hn2.1.1 hKA.1 hn2.2.1.1 (sub_trans hn2.2.2.1.1 (sErase_sub_self A i))
          have hKi : K i = true := by
            cases h : K i
            · exact False.elim (hn2.2.2.2.2.1.1 (sub_sErase_iff.mpr ⟨hKA.1, h⟩))
            · rfl
          have hM'i : M' i = true := hKM' i hKi
          have hM'Ae : inc Ae M' := inc_sErase_of_ssub_true ⟨hM'A, fun heq => hinc.2 (heq ▸ hM'A')⟩ hM'i
          have hM'A'_ss : ssub M' A' := ⟨hM'A', fun heq => hinc.1 (heq ▸ hM'A)⟩
          have hKM'_ss : ssub K M' := ⟨hKM', fun heq => hn2.2.2.2.1.2 (heq ▸ hB'M')⟩
          have hB'M'_ss : ssub B' M' := ⟨hB'M', fun heq => hn2.2.2.2.1.1 (heq ▸ hKM')⟩
          have hQAM' : Q_A M' := ⟨K, hKF, Or.inr ⟨hKM'_ss, hB'M'_ss, hn2.2.2.1, hn2.2.2.2.1, hn2.2.2.2.2.1, inc_symm hM'Ae⟩⟩
          have hle := hA'min M' hM'F hQAM'
          have hlt := sCard_lt_of_ssub hM'A'_ss
          omega
    have hA'i : A' i = true := by
      cases h : A' i
      · exact False.elim (hAe_inc_A'.2 (sub_sErase_iff.mpr ⟨hA'A.1, h⟩))
      · rfl
    have hA'B : inc A' B := by
      constructor
      · intro h; have := h i hA'i; rw [hBi] at this; cases this
      · intro h
        rcases hC1 A' hA'F h hA'A.1 with heq | heq
        · rw [heq, hBi] at hA'i; cases hA'i
        · exact hA'A.2 heq
    have hB'B : inc B' B ∨ ssub B' B := by
      rcases trichotomy B' B with heq | hlt | hgt | hinc
      · exact False.elim (hA'B.2 (heq ▸ hB'A'.1))
      · exact Or.inr hlt
      · exact False.elim (hA'B.2 (sub_trans hgt.1 hB'A'.1))
      · exact Or.inl hinc
    exact ⟨hA'A, hA'B, hB'B, hA'i, hB'i⟩
  obtain ⟨hA'A, hA'B, hB'B, hA'i, hB'i⟩ := hClaim1
  have hnoE_B' : B' ≠ sEmpty n := by
    rcases hN' with hn | hn
    · exact (isN_no_empty hn).2.1
    · exact (isN_no_empty hn).2.1
  have hnoF_B' : B' ≠ sFull n := ne_full_of_false hB'i
  have hnoE_A' : A' ≠ sEmpty n := ne_empty_of_true hA'i
  have hnoF_A' : A' ≠ sFull n := fun heq => compList_ne_full hAG (sub_antisymm (sub_full A) (heq ▸ hA'A.1))
  have hA'G : A' ∈ G := compList_closed hAG hA'F hnoE_A' hnoF_A' (Or.inr hA'A.1)
  have hB'G : B' ∈ G := compList_closed hA'G hB'F hnoE_B' hnoF_B' (Or.inr hB'A'.1)
  -- Observation 1: in (1.1), if B' ⊂ B then B ⊥ K
  have hObs1 : isN K B' Ae A' → ssub B' B → inc B K := by
    intro hn1 hB'sB
    constructor
    · intro hBK; exact hn1.2.2.2.1.2 (sub_trans hB'sB.1 hBK)
    · intro hKB
      exact not_isN_of_free hs.2.1 hKF hB'F hBF hA'F
        ⟨⟨hKB, fun heq => hn1.2.2.2.1.2 (heq ▸ hB'sB.1)⟩,
         hB'sB, hn1.2.2.1, hn1.2.2.2.1, hn1.2.2.2.2.1, inc_symm hA'B⟩
  -- Observation 2: in (1.2), B' ⊥ B
  have hObs2 : isN K B' A' Ae → inc B' B := by
    intro hn2
    rcases hB'B with hinc | hB'sB
    · exact hinc
    · exfalso
      have hKB : sub K B := by
        rcases trichotomy K B with heq | hlt | hgt | hinc
        · exact heq ▸ sub_refl K
        · exact hlt.1
        · exact False.elim (hn2.2.2.2.1.2 (sub_trans hB'sB.1 hgt.1))
        · exfalso
          exact not_isN_of_free hs.2.1 hKF hB'F hA'F hBF
            ⟨hn2.1, hn2.2.1, hB'sB, hn2.2.2.2.1, hinc, hA'B⟩
      have hBAe : sub B Ae := sub_sErase_iff.mpr ⟨hBA.1, hBi⟩
      exact hn2.2.2.2.2.1.1 (sub_trans hKB hBAe)
  -- Claim 2: B' ⊂ T => T comparable to A
  have hClaim2 : ∀ T ∈ F, ssub B' T → comp T A := by
    intro T hTF hB'T
    rcases inc_or_comp T A with hc | hinc
    · exact hc
    · exfalso
      have hTB : inc T B :=
        ⟨fun h => hinc.1 (sub_trans h hBA.1),
         fun h => by
           rcases eq_or_ssub_of_sub h with heq | hss
           · exact hinc.1 (heq ▸ hBA.1)
           · exact hinc.2 (hC2 T hTF hss)⟩
      rcases hB'B with hB'incB | hB'sB
      · exact not_isN_of_free hs.2.1 hBF hB'F hAF hTF
          ⟨hBA, ssub_trans hB'Ae (ssub_sErase hAi), hB'T, inc_symm hB'incB, inc_symm hTB, inc_symm hinc⟩
      · rcases hN' with hn1 | hn2
        · have hBK := hObs1 hn1 hB'sB
          have hKT : ssub K T := by
            rcases trichotomy K T with heq | hlt | hgt | hincK
            · exact False.elim (hn1.2.2.2.1.2 (heq ▸ hB'T.1))
            · exact hlt
            · exact False.elim (hn1.2.2.2.1.2 (sub_trans hB'T.1 hgt.1))
            · exfalso
              exact not_isN_of_free hs.2.1 hKF hB'F hAF hTF
                ⟨ssub_trans hn1.1 (ssub_sErase hAi), ssub_trans hB'Ae (ssub_sErase hAi), hB'T,
                 hn1.2.2.2.1, hincK, inc_symm hinc⟩
          exact not_isN_of_free hs.2.1 hBF hKF hAF hTF
            ⟨hBA, ssub_trans hn1.1 (ssub_sErase hAi), hKT, hBK, inc_symm hTB, inc_symm hinc⟩
        · exact (hObs2 hn2).1 hB'sB.1
  have hB'i_sub_A' : sub (sInsert B' i) A' := sInsert_sub_iff.mpr ⟨hB'A'.1, hA'i⟩
  have hB'iF : sInsert B' i ∉ F := insert_not_mem_of_no_edge hno hB'G hB'i hA'G hB'i_sub_A'
  -- Claim 3: B' ∪ {i} cannot be minimal in any N of F ∪ {B' ∪ {i}}
  have hClaim3 : ¬ isMinN F (sInsert B' i) := by
    intro hmin
    have hcontra : ∀ (Z X Y : SetN n), Z ∈ F → X ∈ F → Y ∈ F →
        ssub B' Z → ssub Z X → ssub Z Y → ssub (sInsert B' i) X →
        inc (sInsert B' i) Z → inc (sInsert B' i) Y → inc X Y → False := by
      intro Z X Y hZF hXF hYF hB'Z hZX hZY hB'iX hB'iZ hB'iY hXY
      have hZi : Z i = false := by
        cases h : Z i
        · rfl
        · exact False.elim (hB'iZ.1 (sInsert_sub_iff.mpr ⟨hB'Z.1, h⟩))
      have hYi : Y i = false := by
        cases h : Y i
        · rfl
        · exact False.elim (hB'iY.1 (sInsert_sub_iff.mpr ⟨sub_trans hB'Z.1 hZY.1, h⟩))
      have hXi : X i = true := hB'iX.1 i (sInsert_self_true B' i)
      have hZAe : ssub Z Ae := by
        rcases hClaim2 Z hZF hB'Z with h1 | h2
        · have hsubZ : sub Z Ae := sub_sErase_iff.mpr ⟨h1, hZi⟩
          exact ⟨hsubZ, fun heq => hAeF (heq ▸ hZF)⟩
        · exfalso; have := h2 i hAi; rw [hZi] at this; cases this
      have hYAe : ssub Y Ae := by
        rcases hClaim2 Y hYF (ssub_trans hB'Z hZY) with h1 | h2
        · have hsubY : sub Y Ae := sub_sErase_iff.mpr ⟨h1, hYi⟩
          exact ⟨hsubY, fun heq => hAeF (heq ▸ hYF)⟩
        · exfalso; have := h2 i hAi; rw [hYi] at this; cases this
      have hXA : ssub X A := by
        rcases hClaim2 X hXF (ssub_trans hB'Z hZX) with h1 | h2
        · exact ⟨h1, fun heq => hXY.2 (sub_trans hYAe.1 (sub_trans (sErase_sub_self A i) (heq.symm ▸ sub_refl A)))⟩
        · exact False.elim (hXY.2 (sub_trans hYAe.1 (sub_trans (sErase_sub_self A i) h2)))
      have hX_inc_Ae : inc X Ae := inc_symm (inc_sErase_of_ssub_true hXA hXi)
      have hXB : inc X B := by
        constructor
        · intro h; have := h i hXi; rw [hBi] at this; cases this
        · intro h
          rcases hC1 X hXF h hXA.1 with heq | heq
          · rw [heq, hBi] at hXi; cases hXi
          · exact hXA.2 heq
      have hZB_case : inc Z B ∨ ssub Z B := by
        rcases trichotomy Z B with heq | hlt | hgt | hinc
        · exact False.elim (hXB.2 (heq ▸ hZX.1))
        · exact Or.inr hlt
        · exact False.elim (hXB.2 (sub_trans hgt.1 hZX.1))
        · exact Or.inl hinc
      rcases hZB_case with hZB_inc | hZB_ss
      · have hBAe_ss : ssub B Ae := ⟨sub_sErase_iff.mpr ⟨hBA.1, hBi⟩, fun heq => hAeF (heq ▸ hBF)⟩
        have hQBT : Q_B Z := ⟨X, B, hXF, hBF, Or.inl ⟨hBAe_ss, hZAe, hZX, inc_symm hZB_inc, inc_symm hXB, inc_symm hX_inc_Ae⟩⟩
        have hle := hB'max Z hZF hQBT
        have hlt := sCard_lt_of_ssub hB'Z
        omega
      · exfalso
        have hB'sB : ssub B' B := ssub_trans hB'Z hZB_ss
        rcases hN' with hn1 | hn2
        · have hBK := hObs1 hn1 hB'sB
          have hZK : inc Z K :=
            ⟨fun h => hn1.2.2.2.1.2 (sub_trans hB'Z.1 h),
             fun h => hBK.2 (sub_trans h hZB_ss.1)⟩
          have hXK : inc K X :=
            ⟨fun h => not_isN_of_free hs.2.1 hKF hZF hXF hBF
               ⟨⟨h, fun heq => hZK.1 (heq ▸ hZX.1)⟩, hZX, hZB_ss, inc_symm hZK, inc_symm hBK, hXB⟩,
             fun h => hn1.2.2.2.1.2 (sub_trans hB'Z.1 (sub_trans hZX.1 h))⟩
          have hQBT : Q_B Z := ⟨X, K, hXF, hKF, Or.inl ⟨hn1.1, hZAe, hZX, inc_symm hZK, hXK, inc_symm hX_inc_Ae⟩⟩
          have hle := hB'max Z hZF hQBT
          have hlt := sCard_lt_of_ssub hB'Z
          omega
        · exact (hObs2 hn2).1 hB'sB.1
    rcases simplified_min hs hB'F (ssub_sInsert hB'i) hmin with
      ⟨Z, X, Y, hZF, hXF, hYF, hn, hB'Z⟩ | ⟨Z, X, Y, hZF, hXF, hYF, hn, hB'Z⟩
    · exact hcontra Z X Y hZF hXF hYF hB'Z hn.2.1 hn.2.2.1 hn.1 hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2
    · -- Case 2: isN Z (B' ∪ {i}) X Y => Z ⊂ X, B' ∪ {i} ⊂ X, B' ∪ {i} ⊂ Y, Z ⊥ B' ∪ {i}, Z ⊥ Y, X ⊥ Y
      have hZi : Z i = false := by
        cases h : Z i
        · rfl
        · exact False.elim (hn.2.2.2.1.2 (sInsert_sub_iff.mpr ⟨hB'Z.1, h⟩))
      have hXi : X i = true := hn.2.1.1 i (sInsert_self_true B' i)
      have hB'Y : ssub B' Y := ssub_of_sub_of_ssub (sub_sInsert_self B' i) hn.2.2.1
      have hZAe : ssub Z Ae := by
        rcases hClaim2 Z hZF hB'Z with h1 | h2
        · exact ⟨sub_sErase_iff.mpr ⟨h1, hZi⟩, fun heq => hAeF (heq ▸ hZF)⟩
        · exfalso; have := h2 i hAi; rw [hZi] at this; cases this
      have hYA : ssub Y A := by
        rcases hClaim2 Y hYF hB'Y with h1 | h2
        · exact ⟨h1, fun heq => hn.2.2.2.2.1.1 (by rw [heq]; exact sub_trans hZAe.1 (sErase_sub_self A i))⟩
        · exact False.elim (hn.2.2.2.2.1.1 (sub_trans (sub_trans hZAe.1 (sErase_sub_self A i)) h2))
      have hXA : ssub X A := by
        rcases hClaim2 X hXF (ssub_trans hB'Z hn.1) with h1 | h2
        · exact ⟨h1, fun heq => hn.2.2.2.2.2.2 (by rw [heq]; exact hYA.1)⟩
        · exact False.elim (hn.2.2.2.2.2.2 (sub_trans hYA.1 h2))
      have hX_inc_Ae : inc X Ae := inc_symm (inc_sErase_of_ssub_true hXA hXi)
      have hXB : inc X B := by
        constructor
        · intro h; have := h i hXi; rw [hBi] at this; cases this
        · intro h
          rcases hC1 X hXF h hXA.1 with heq | heq
          · rw [heq, hBi] at hXi; cases hXi
          · exact hXA.2 heq
      have hZB_case : inc Z B ∨ ssub Z B := by
        rcases trichotomy Z B with heq | hlt | hgt | hinc
        · exact False.elim (hXB.2 (heq ▸ hn.1.1))
        · exact Or.inr hlt
        · exact False.elim (hXB.2 (sub_trans hgt.1 hn.1.1))
        · exact Or.inl hinc
      rcases hZB_case with hZB_inc | hZB_ss
      · have hBAe_ss : ssub B Ae := ⟨sub_sErase_iff.mpr ⟨hBA.1, hBi⟩, fun heq => hAeF (heq ▸ hBF)⟩
        have hQBT' : Q_B Z := ⟨X, B, hXF, hBF, Or.inl ⟨hBAe_ss, hZAe, hn.1, inc_symm hZB_inc, inc_symm hXB, inc_symm hX_inc_Ae⟩⟩
        have hle := hB'max Z hZF hQBT'
        have hlt := sCard_lt_of_ssub hB'Z
        omega
      · have hB'sB : ssub B' B := ssub_trans hB'Z hZB_ss
        rcases hN' with hn1 | hn2
        · have hBK := hObs1 hn1 hB'sB
          have hZK : inc Z K :=
            ⟨fun h => hn1.2.2.2.1.2 (sub_trans hB'Z.1 h),
             fun h => hBK.2 (sub_trans h hZB_ss.1)⟩
          have hXK : inc K X :=
            ⟨fun h => not_isN_of_free hs.2.1 hKF hZF hXF hBF
               ⟨⟨h, fun heq => hZK.1 (heq ▸ hn.1.1)⟩, hn.1, hZB_ss, inc_symm hZK, inc_symm hBK, hXB⟩,
             fun h => hn1.2.2.2.1.2 (sub_trans hB'Z.1 (sub_trans hn.1.1 h))⟩
          have hQBT' : Q_B Z := ⟨X, K, hXF, hKF, Or.inl ⟨hn1.1, hZAe, hn.1, inc_symm hZK, hXK, inc_symm hX_inc_Ae⟩⟩
          have hle := hB'max Z hZF hQBT'
          have hlt := sCard_lt_of_ssub hB'Z
          omega
        · exact (hObs2 hn2).1 hB'sB.1
  -- Claim 4: ∃ D' ∈ F, M ∪ {i} ⊂ D' ⊂ B' ∪ {i}
  have hB'i_max : isMaxN F (sInsert B' i) := by
    rcases sat_gives_role hs hB'iF with hmin | hmax
    · exact False.elim (hClaim3 hmin)
    · exact hmax
  have hClaim4 : ∃ D' ∈ F, ssub Mi D' ∧ ssub D' (sInsert B' i) := by
    have handle_case1 : ∀ (Y Z X : SetN n), Y ∈ F → Z ∈ F → X ∈ F →
        isN Y Z (sInsert B' i) X → ∃ D' ∈ F, ssub Mi D' ∧ ssub D' (sInsert B' i) := by
      intro Y Z X hYF hZF hXF ⟨hYBi, hZBi, hZX, hYZ, hYX, hBiX⟩
      have hDi : ∃ D', (D' = Y ∨ D' = Z) ∧ D' i = true := by
        by_cases hYi : Y i = true
        · exact ⟨Y, Or.inl rfl, hYi⟩
        · by_cases hZi : Z i = true
          · exact ⟨Z, Or.inr rfl, hZi⟩
          · exfalso
            have hYf : Y i = false := by cases h : Y i <;> simp_all
            have hZf : Z i = false := by cases h : Z i <;> simp_all
            have hYB : sub Y B' := sub_sInsert_of_false hYBi.1 hYf
            have hZB : sub Z B' := sub_sInsert_of_false hZBi.1 hZf
            have hYneB : Y ≠ B' := fun heq => hYZ.2 (heq ▸ hZB)
            have hZneB : Z ≠ B' := fun heq => hYX.1 (sub_trans hYB (heq ▸ hZX.1))
            have hXB : inc B' X :=
              ⟨fun h => hYX.1 (sub_trans hYB h),
               fun h => hBiX.2 (sub_trans h (sub_sInsert_self B' i))⟩
            exact not_isN_of_free hs.2.1 hYF hZF hB'F hXF
              ⟨⟨hYB, hYneB⟩, ⟨hZB, hZneB⟩, hZX, hYZ, hYX, hXB⟩
      obtain ⟨D', hDYZ, hD'i⟩ := hDi
      have ⟨hD'F, hD'Bi⟩ : D' ∈ F ∧ ssub D' (sInsert B' i) := by
        rcases hDYZ with rfl | rfl; exact ⟨hYF, hYBi⟩; exact ⟨hZF, hZBi⟩
      have hD'A : sub D' A := sub_trans hD'Bi.1 (sub_trans hB'i_sub_A' hA'A.1)
      have hD'G : D' ∈ G := compList_closed hAG hD'F (ne_empty_of_true hD'i)
        (fun heq => compList_ne_full hAG (sub_antisymm (sub_full A) (heq ▸ hD'A)))
        (Or.inr hD'A)
      have hMD' : ssub M D' := by
        rcases hMcomp D' hD'G with h1 | h2
        · exact ⟨h1, fun heq => by rw [← heq, hMi] at hD'i; cases hD'i⟩
        · exfalso; have := h2 i hD'i; rw [hMi] at this; cases this
      have hMiF : Mi ∉ F := insert_not_mem_of_no_edge hno hMG hMi hAG (sub_trans hMiA.1 (sub_refl A))
      exact ⟨D', hD'F, ⟨sInsert_sub_iff.mpr ⟨hMD'.1, hD'i⟩, fun heq => hMiF (heq ▸ hD'F)⟩, hD'Bi⟩
    have hB'i_ss_A' : ssub (sInsert B' i) A' := ⟨hB'i_sub_A', fun heq => hB'iF (heq ▸ hA'F)⟩
    rcases simplified_max hs hA'F hB'i_ss_A' hB'i_max with
      ⟨Y, Z, X, hYF, hZF, hXF, hn, _⟩ | ⟨Y, Z, X, hYF, hZF, hXF, hn, hXA'⟩
    · exact handle_case1 Y Z X hYF hZF hXF hn
    · rcases hn with ⟨hYX, hZX, hZBi, hYZ, hYBi, hXBi⟩
      have hZi : Z i = true := by
        by_cases hZi : Z i = true
        · exact hZi
        · exfalso
          have hZf : Z i = false := by cases h : Z i <;> simp_all
          have hZB' : sub Z B' := sub_sInsert_of_false hZBi.1 hZf
          have hYB' : inc Y B' :=
            ⟨fun h => hYBi.1 (sub_trans h (sub_sInsert_self B' i)),
             fun h => hYZ.2 (sub_trans hZB' h)⟩
          have hB'X : ssub B' X := by
            rcases trichotomy B' X with heq | hlt | hgt | hinc
            · exfalso; subst heq; exact hYB'.1 hYX.1
            · exact hlt
            · exact False.elim (hYB'.1 (sub_trans hYX.1 hgt.1))
            · exfalso
              exact not_isN_of_free hs.2.1 hYF hZF hXF hB'F
                ⟨hYX, hZX, ⟨hZB', fun heq => hinc.1 (heq ▸ hZX.1)⟩, hYZ, hYB', inc_symm hinc⟩
          have hXi : X i = false := by
            cases h : X i
            · rfl
            · exact False.elim (hXBi.2 (sInsert_sub_iff.mpr ⟨hB'X.1, h⟩))
          have hXAe : ssub X Ae := ⟨sub_sErase_iff.mpr ⟨sub_trans hXA'.1 hA'A.1, hXi⟩,
            fun heq => hAeF (heq ▸ hXF)⟩
          have hX_inc_A' : inc Ae A' := hAe_inc_A'
          have hXB_case : inc X B ∨ ssub X B := by
            rcases trichotomy X B with heq | hlt | hgt | hinc
            · exact False.elim (hA'B.2 (heq ▸ hXA'.1))
            · exact Or.inr hlt
            · exact False.elim (hA'B.2 (sub_trans hgt.1 hXA'.1))
            · exact Or.inl hinc
          rcases hXB_case with hXB_inc | hXB_ss
          · have hBAe_ss : ssub B Ae := ⟨sub_sErase_iff.mpr ⟨hBA.1, hBi⟩, fun heq => hAeF (heq ▸ hBF)⟩
            have hQBX : Q_B X := ⟨A', B, hA'F, hBF, Or.inl ⟨hBAe_ss, hXAe, hXA', inc_symm hXB_inc, inc_symm hA'B, hX_inc_A'⟩⟩
            have hle := hB'max X hXF hQBX
            have hlt := sCard_lt_of_ssub hB'X
            omega
          · have hB'sB : ssub B' B := ssub_trans hB'X hXB_ss
            rcases hN' with hn1 | hn2
            · have hBK := hObs1 hn1 hB'sB
              have hXK : inc K X :=
                ⟨fun h => hBK.2 (sub_trans h hXB_ss.1),
                 fun h => hn1.2.2.2.1.2 (sub_trans hB'X.1 h)⟩
              have hQBX : Q_B X := ⟨A', K, hA'F, hKF, Or.inl ⟨hn1.1, hXAe, hXA', hXK, hn1.2.2.2.2.1, hn1.2.2.2.2.2⟩⟩
              have hle := hB'max X hXF hQBX
              have hlt := sCard_lt_of_ssub hB'X
              omega
            · exact (hObs2 hn2).1 hB'sB.1
      have hZA : sub Z A := sub_trans hZBi.1 (sub_trans hB'i_sub_A' hA'A.1)
      have hZG : Z ∈ G := compList_closed hAG hZF (ne_empty_of_true hZi)
        (fun heq => compList_ne_full hAG (sub_antisymm (sub_full A) (heq ▸ hZA)))
        (Or.inr hZA)
      have hMZ : ssub M Z := by
        rcases hMcomp Z hZG with h1 | h2
        · exact ⟨h1, fun heq => by rw [← heq, hMi] at hZi; cases hZi⟩
        · exfalso; have := h2 i hZi; rw [hMi] at this; cases this
      have hMiF : Mi ∉ F := insert_not_mem_of_no_edge hno hMG hMi hAG hMiA.1
      exact ⟨Z, hZF, ⟨sInsert_sub_iff.mpr ⟨hMZ.1, hZi⟩, fun heq => hMiF (heq ▸ hZF)⟩, hZBi⟩
  obtain ⟨D', hD'F, hMiD', hD'Bi⟩ := hClaim4
  have hD'i : D' i = true := hMiD'.1 i (sInsert_self_true M i)
  have hD'A' : ssub D' A' := ssub_of_ssub_of_sub hD'Bi hB'i_sub_A'
  have hB'D' : inc B' D' :=
    ⟨fun h => hD'Bi.2 (sub_antisymm hD'Bi.1 (sInsert_sub_iff.mpr ⟨h, hD'i⟩)),
     fun h => by have := h i hD'i; rw [hB'i] at this; cases this⟩
  -- Claim 5: no T strictly between B' and A', and B' ⊂ T' => A' ⊆ T'
  have hClaim5a : ∀ T ∈ F, sub B' T → sub T A' → T = B' ∨ T = A' := by
    intro T hTF hB'T hTA'
    by_cases heqB : T = B'
    · exact Or.inl heqB
    · by_cases heqA : T = A'
      · exact Or.inr heqA
      · exfalso
        have hB'T_ss : ssub B' T := ⟨hB'T, fun h => heqB h.symm⟩
        have hTA'_ss : ssub T A' := ⟨hTA', heqA⟩
        rcases hN' with hn1 | hn2
        · -- (1.1): isN K B' Ae A'
          have hKT : inc K T :=
            ⟨fun h => hn1.2.2.2.2.1.1 (sub_trans h hTA'),
             fun h => hn1.2.2.2.1.2 (sub_trans hB'T h)⟩
          cases hTi : T i
          · have hTAe : ssub T Ae := ⟨sub_sErase_iff.mpr ⟨sub_trans hTA' hA'A.1, hTi⟩,
              fun heq => hAeF (heq ▸ hTF)⟩
            have hQBT : Q_B T := ⟨A', K, hA'F, hKF, Or.inl ⟨hn1.1, hTAe, hTA'_ss, hKT, hn1.2.2.2.2.1, hn1.2.2.2.2.2⟩⟩
            have hle := hB'max T hTF hQBT
            have hlt := sCard_lt_of_ssub hB'T_ss
            omega
          · have hAeT : inc Ae T := inc_sErase_of_ssub_true (ssub_trans hTA'_ss hA'A) hTi
            have hQAT : Q_A T := ⟨K, hKF, Or.inl ⟨hn1.1, hn1.2.1, hB'T_ss, hn1.2.2.2.1, hKT, hAeT⟩⟩
            have hle := hA'min T hTF hQAT
            have hlt := sCard_lt_of_ssub hTA'_ss
            omega
        · -- (1.2): isN K B' A' Ae
          cases hTi : T i
          · have hTAe : ssub T Ae := ⟨sub_sErase_iff.mpr ⟨sub_trans hTA' hA'A.1, hTi⟩,
              fun heq => hAeF (heq ▸ hTF)⟩
            have hKT : inc K T :=
              ⟨fun h => hn2.2.2.2.2.1.1 (sub_trans h hTAe.1),
               fun h => hn2.2.2.2.1.2 (sub_trans hB'T h)⟩
            have hQBT : Q_B T := ⟨A', K, hA'F, hKF, Or.inr ⟨hn2.1, hTA'_ss, hTAe, hKT, hn2.2.2.2.2.1, hn2.2.2.2.2.2⟩⟩
            have hle := hB'max T hTF hQBT
            have hlt := sCard_lt_of_ssub hB'T_ss
            omega
          · have hAeT : inc T Ae := inc_symm (inc_sErase_of_ssub_true (ssub_trans hTA'_ss hA'A) hTi)
            have hTB : inc B T :=
              ⟨fun h => by
                 rcases hC1 T hTF h (sub_trans hTA' hA'A.1) with heq | heq
                 · rw [heq, hBi] at hTi; cases hTi
                 · exact hA'A.2 (sub_antisymm hA'A.1 (heq ▸ hTA')),
               fun h => by have := h i hTi; rw [hBi] at this; cases this⟩
            have hB'incB := hObs2 hn2
            have hBAe_ss : ssub B Ae := ⟨sub_sErase_iff.mpr ⟨hBA.1, hBi⟩, fun heq => hAeF (heq ▸ hBF)⟩
            have hQAT' : Q_A T := ⟨B, hBF, Or.inl ⟨hBAe_ss, hn2.2.2.1, hB'T_ss, inc_symm hB'incB, hTB, inc_symm hAeT⟩⟩
            have hle := hA'min T hTF hQAT'
            have hlt := sCard_lt_of_ssub hTA'_ss
            omega
  have hClaim5b : ∀ T' ∈ F, ssub B' T' → sub A' T' := by
    intro T' hT'F hB'T'
    by_cases hA'T' : sub A' T'
    · exact hA'T'
    · exfalso
      have hT'A' : ¬ sub T' A' := fun h => by
        rcases hClaim5a T' hT'F hB'T'.1 h with heq | heq
        · exact hB'T'.2 heq.symm
        · exact hA'T' (heq ▸ sub_refl A')
      have hD'T' : sub D' T' := by
        rcases trichotomy D' T' with heq | hlt | hgt | hinc
        · exact heq ▸ sub_refl D'
        · exact hlt.1
        · exact False.elim (hB'D'.1 (sub_trans hB'T'.1 hgt.1))
        · exfalso
          exact not_isN_of_free hs.2.1 hD'F hB'F hA'F hT'F
            ⟨hD'A', hB'A', hB'T', inc_symm hB'D', hinc, ⟨hA'T', hT'A'⟩⟩
      obtain ⟨M', hM'F, hB'M', hD'M', hM'A', hM'T'⟩ :=
        butterfly_midpoint hs hB'F hD'F hA'F hT'F hB'A'.1 hB'T'.1 hD'A'.1 hD'T'
      rcases hClaim5a M' hM'F hB'M' hM'A' with heq | heq
      · exact hB'D'.2 (heq ▸ hD'M')
      · exact hA'T' (heq ▸ hM'T')
  -- Claim 6: A' \ {i} cannot be minimal in any N of F ∪ {A' \ {i}}
  have hM_sub_A'e : sub M (sErase A' i) := sub_sErase_iff.mpr ⟨sub_trans hMiD'.1 hD'A'.1 |> fun h => sub_trans (sub_sInsert_self M i) h, hMi⟩
  have hA'eF : sErase A' i ∉ F := erase_not_mem_of_no_edge hno hMG hA'G hA'i hM_sub_A'e
  have hB'_ss_A'e : ssub B' (sErase A' i) :=
    ⟨sub_sErase_iff.mpr ⟨hB'A'.1, hB'i⟩, fun heq => hB'iF (by rw [heq, sInsert_erase hA'i]; exact hA'F)⟩
  have hClaim6 : ¬ isMinN F (sErase A' i) := by
    intro hmin
    rcases simplified_min hs hB'F hB'_ss_A'e hmin with
      ⟨Z, _, _, hZF, _, _, hn, hB'Z⟩ | ⟨Z, _, _, hZF, _, _, hn, hB'Z⟩
    · exact hn.2.2.2.1.1 (sub_trans (sErase_sub_self A' i) (hClaim5b Z hZF hB'Z))
    · exact hn.2.2.2.1.2 (sub_trans (sErase_sub_self A' i) (hClaim5b Z hZF hB'Z))
  exact ⟨A', B', hA'A, hA'G, hB'G, hB'A', hA'i, hB'i,
    ssub_of_sub_of_ssub (sub_sInsert_self M i) (ssub_trans hMiD' hD'A'),
    ssub_trans hMiD' hD'A', hClaim3, ⟨D', hD'F, hMiD', hD'Bi⟩, hClaim5a, hClaim5b, hClaim6⟩

/-- Upgraded Proposition 8 (`prop:main result`):
    For any `i` with `M i = false`, `M ∪ {i} ≠ [n]`, and `i` not bad,
    there exists an `i`-edge `(S, S ∪ {i})` with BOTH endpoints in `G`. -/
theorem prop_main_in_G {n : Nat} {F : List (SetN n)} (hs : isNSaturated F)
    {X0 M : SetN n} (hMG : M ∈ compList F X0)
    (hMcomp : ∀ W ∈ compList F X0, comp M W)
    {i : Fin n} (hMi : M i = false) (hMi_neF : sInsert M i ≠ sFull n)
    (hnotmax : ¬ (sInsert M i ∉ F ∧ isMaxN F (sInsert M i))) :
    ∃ S ∈ compList F X0, S i = false ∧ sInsert S i ∈ compList F X0 := by
  by_cases hex : ∃ S ∈ compList F X0, S i = false ∧ sInsert S i ∈ compList F X0
  · exact hex
  · exfalso
    have hno : ∀ W ∈ compList F X0, W i = false → sInsert W i ∉ compList F X0 :=
      fun W hW hWi hWiG => hex ⟨W, hW, hWi, hWiG⟩
    have descent : ∀ k : Nat, ∀ A B, StepState F (compList F X0) M i A B → sCard A ≤ k → False := by
      intro k
      induction k with
      | zero =>
        intro A _ hst hk
        have hlt := sCard_lt_of_ssub hst.2.2.1
        omega
      | succ k ih =>
        intro A B hst hk
        obtain ⟨A', B', hAA', hst'⟩ := step_decreases hs hMG hMcomp hMi hno hst
        have hlt := sCard_lt_of_ssub hAA'
        exact ih A' B' hst' (by omega)
    obtain ⟨A0, B0, hst0⟩ := base_gives_StepState hs hMG hMcomp hMi hMi_neF hnotmax hno
    exact descent (sCard A0) A0 B0 hst0 (Nat.le_refl _)

-- ============================================================================
-- Section 8: Acyclic unique-color-edge forest bound (|E| <= |V| - 1)
-- ============================================================================

inductive ReachE {n : Nat} (es : List (Fin n × SetN n)) : SetN n → SetN n → Prop
  | refl (X : SetN n) : ReachE es X X
  | step_fwd {X : SetN n} {i : Fin n} {S : SetN n} :
      ReachE es X S → (i, S) ∈ es → ReachE es X (sInsert S i)
  | step_bwd {X : SetN n} {i : Fin n} {S : SetN n} :
      ReachE es X (sInsert S i) → (i, S) ∈ es → ReachE es X S

theorem ReachE_trans {n : Nat} {es : List (Fin n × SetN n)} {X Y Z : SetN n}
    (h1 : ReachE es X Y) (h2 : ReachE es Y Z) : ReachE es X Z := by
  induction h2 with
  | refl => exact h1
  | step_fwd _ hm ih => exact ReachE.step_fwd ih hm
  | step_bwd _ hm ih => exact ReachE.step_bwd ih hm

theorem ReachE_symm {n : Nat} {es : List (Fin n × SetN n)} {X Y : SetN n}
    (h : ReachE es X Y) : ReachE es Y X := by
  induction h with
  | refl => exact ReachE.refl _
  | step_fwd _ hm ih => exact ReachE_trans (ReachE.step_bwd (ReachE.refl _) hm) ih
  | step_bwd _ hm ih => exact ReachE_trans (ReachE.step_fwd (ReachE.refl _) hm) ih

theorem ReachE_mono {n : Nat} {es1 es2 : List (Fin n × SetN n)}
    (hsub : ∀ e ∈ es1, e ∈ es2) {X Y : SetN n} (h : ReachE es1 X Y) : ReachE es2 X Y := by
  induction h with
  | refl => exact ReachE.refl _
  | step_fwd _ hm ih => exact ReachE.step_fwd ih (hsub _ hm)
  | step_bwd _ hm ih => exact ReachE.step_bwd ih (hsub _ hm)

theorem ReachE_preserves_coord {n : Nat} {es : List (Fin n × SetN n)} {i : Fin n}
    (habs : ∀ e ∈ es, e.1 ≠ i) {X Y : SetN n} (h : ReachE es X Y) : X i = Y i := by
  induction h with
  | refl => rfl
  | step_fwd _ hm ih =>
    have hne : i ≠ _ := (habs _ hm).symm
    rw [ih, sInsert_ne_true _ hne]
  | step_bwd _ hm ih =>
    have hne : i ≠ _ := (habs _ hm).symm
    rw [ih, sInsert_ne_true _ hne]

-- Index of first occurrence in a list
def idxOf {α : Type} [DecidableEq α] : List α → α → Nat
  | [], _ => 0
  | x :: xs, y => if x = y then 0 else idxOf xs y + 1

theorem idxOf_lt_length {α : Type} [DecidableEq α] {l : List α} {x : α} (h : x ∈ l) :
    idxOf l x < l.length := by
  induction l with
  | nil => cases h
  | cons a as ih =>
    simp only [idxOf, List.length_cons]
    by_cases hax : a = x
    · simp [hax]
    · simp [hax]
      cases List.mem_cons.mp h with
      | inl heq => exact False.elim (hax heq.symm)
      | inr hm => have := ih hm; omega

theorem idxOf_inj {α : Type} [DecidableEq α] {l : List α} {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (heq : idxOf l x = idxOf l y) : x = y := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    simp only [idxOf] at heq
    by_cases hax : a = x
    · by_cases hay : a = y
      · exact hax.symm.trans hay
      · rw [ite_eq_left hax, ite_eq_right hay] at heq; omega
    · by_cases hay : a = y
      · rw [ite_eq_right hax, ite_eq_left hay] at heq; omega
      · rw [ite_eq_right hax, ite_eq_right hay] at heq
        exact ih (by cases List.mem_cons.mp hx with | inl h => exact False.elim (hax h.symm) | inr m => exact m)
                 (by cases List.mem_cons.mp hy with | inl h => exact False.elim (hay h.symm) | inr m => exact m)
                 (Nat.succ.inj heq)

noncomputable def isMinRep {n : Nat} (V : List (SetN n)) (es : List (Fin n × SetN n))
    (X : SetN n) : Prop :=
  open Classical in X ∈ V ∧ ∀ Y ∈ V, ReachE es X Y → idxOf V X ≤ idxOf V Y

noncomputable def numReps {n : Nat} (V : List (SetN n)) (es : List (Fin n × SetN n)) : Nat :=
  open Classical in V.countP (fun X => decide (isMinRep V es X))

theorem exists_minRep {n : Nat} (V : List (SetN n)) (es : List (Fin n × SetN n))
    {X : SetN n} (hXV : X ∈ V) :
    ∃ R ∈ V, ReachE es X R ∧ isMinRep V es R := by
  classical
  have aux : ∀ k : Nat, ∀ W ∈ V, ReachE es X W → idxOf V W ≤ k →
      ∃ R ∈ V, ReachE es X R ∧ isMinRep V es R := by
    intro k
    induction k with
    | zero =>
      intro W hWV hXW hk
      refine ⟨W, hWV, hXW, hWV, ?_⟩
      intro Y _ _; omega
    | succ k ih =>
      intro W hWV hXW hk
      by_cases hex : ∃ Y ∈ V, ReachE es W Y ∧ idxOf V Y < idxOf V W
      · obtain ⟨Y, hYV, hWY, hlt⟩ := hex
        exact ih Y hYV (ReachE_trans hXW hWY) (by omega)
      · refine ⟨W, hWV, hXW, hWV, ?_⟩
        intro Y hYV hWY
        by_cases hlt : idxOf V Y < idxOf V W
        · exact False.elim (hex ⟨Y, hYV, hWY, hlt⟩)
        · omega
  exact aux (idxOf V X) X hXV (ReachE.refl X) (Nat.le_refl _)

theorem countP_dec_one_drop {α : Type} (l : List α) (hnd : l.Nodup)
    (P Q : α → Prop) (hP : DecidablePred P) (hQ : DecidablePred Q)
    (target : α) (ht : target ∈ l) (htP : P target)
    (hiff : ∀ x ∈ l, Q x ↔ P x ∧ x ≠ target) :
    l.countP (fun x => decide (Q x)) + 1 = l.countP (fun x => decide (P x)) := by
  induction l with
  | nil => cases ht
  | cons a as ih =>
    have ⟨hani, has⟩ := List.nodup_cons.mp hnd
    simp only [List.countP_cons]
    by_cases hat : a = target
    · subst hat
      have hrest : as.countP (fun x => decide (Q x)) = as.countP (fun x => decide (P x)) := by
        apply List.countP_congr
        intro x hx
        have hne : x ≠ a := fun h => hani (h ▸ hx)
        have hix := hiff x (List.mem_cons_of_mem a hx)
        simp [hix, hne]
      have hQa : ¬ Q a := fun h => ((hiff a List.mem_cons_self).mp h).2 rfl
      simp [htP, hQa, hrest]
    · have hts : target ∈ as := by
        cases List.mem_cons.mp ht with
        | inl h => exact False.elim (hat h.symm)
        | inr m => exact m
      have hih := ih has hts (fun x hx => hiff x (List.mem_cons_of_mem a hx))
      have hia : Q a ↔ P a := by
        have := hiff a List.mem_cons_self
        simp [hat] at this; exact this
      by_cases hPa : P a
      · have hQa := hia.mpr hPa
        simp [hPa, hQa]; omega
      · have hQa : ¬ Q a := fun h => hPa (hia.mp h)
        simp [hPa, hQa]; omega

theorem ReachE_cons_split {n : Nat} {es : List (Fin n × SetN n)} {i : Fin n} {S X Y : SetN n}
    (h : ReachE ((i, S) :: es) X Y) :
    ReachE es X Y ∨
    (ReachE es X S ∧ ReachE es (sInsert S i) Y) ∨
    (ReachE es X (sInsert S i) ∧ ReachE es S Y) := by
  induction h with
  | refl => exact Or.inl (ReachE.refl _)
  | @step_fwd j T _ hm ih =>
    cases List.mem_cons.mp hm with
    | inl heq =>
      have hj : j = i := congrArg Prod.fst heq
      have hT : T = S := congrArg Prod.snd heq
      subst hj; subst hT
      rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨h1, ReachE.refl _⟩)
      · exact Or.inr (Or.inl ⟨h1, ReachE.refl _⟩)
      · exact Or.inl h1
    | inr hms =>
      rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (ReachE.step_fwd h1 hms)
      · exact Or.inr (Or.inl ⟨h1, ReachE.step_fwd h2 hms⟩)
      · exact Or.inr (Or.inr ⟨h1, ReachE.step_fwd h2 hms⟩)
  | @step_bwd j T _ hm ih =>
    cases List.mem_cons.mp hm with
    | inl heq =>
      have hj : j = i := congrArg Prod.fst heq
      have hT : T = S := congrArg Prod.snd heq
      subst hj; subst hT
      rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inr ⟨h1, ReachE.refl _⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inr ⟨h1, ReachE.refl _⟩)
    | inr hms =>
      rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (ReachE.step_bwd h1 hms)
      · exact Or.inr (Or.inl ⟨h1, ReachE.step_bwd h2 hms⟩)
      · exact Or.inr (Or.inr ⟨h1, ReachE.step_bwd h2 hms⟩)

theorem numReps_cons_drop {n : Nat} {V : List (SetN n)} (hnd : V.Nodup)
    {es : List (Fin n × SetN n)} {i : Fin n} {S : SetN n}
    (hS : S ∈ V) (hSi : sInsert S i ∈ V) (hdisc : ¬ ReachE es S (sInsert S i)) :
    numReps V ((i, S) :: es) + 1 = numReps V es := by
  classical
  let es' := (i, S) :: es
  obtain ⟨r1, hr1V, hSr1, hr1min⟩ := exists_minRep V es hS
  obtain ⟨r2, hr2V, hSir2, hr2min⟩ := exists_minRep V es hSi
  have hr1_ne_r2 : r1 ≠ r2 := fun heq => hdisc (ReachE_trans hSr1 (heq ▸ ReachE_symm hSir2))
  have hidx_ne : idxOf V r1 ≠ idxOf V r2 := fun h => hr1_ne_r2 (idxOf_inj hr1V hr2V h)
  -- Pick the larger-index rep as target (it is dropped from minReps!)
  have drop_case : ∀ (u v ru rv : SetN n),
      ru ∈ V → rv ∈ V → ReachE es u ru → ReachE es v rv →
      isMinRep V es ru → isMinRep V es rv →
      idxOf V ru < idxOf V rv →
      ((u = S ∧ v = sInsert S i) ∨ (u = sInsert S i ∧ v = S)) →
      numReps V es' + 1 = numReps V es := by
    intro u v ru rv hruV hrvV huru hvrv hrumin hrvmin hlt huv
    have huv_e : ReachE es' u v := by
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ReachE.step_fwd (ReachE.refl _) List.mem_cons_self
      · exact ReachE.step_bwd (ReachE.refl _) List.mem_cons_self
    have hrurv_e : ReachE es' rv ru :=
      ReachE_trans (ReachE_mono (fun _ hm => List.mem_cons_of_mem _ hm) (ReachE_symm hvrv))
        (ReachE_trans (ReachE_symm huv_e) (ReachE_mono (fun _ hm => List.mem_cons_of_mem _ hm) huru))
    have hiff : ∀ x ∈ V, isMinRep V es' x ↔ isMinRep V es x ∧ x ≠ rv := by
      intro x hxV
      constructor
      · intro ⟨_, hxmin⟩
        have hxmin_old : isMinRep V es x :=
          ⟨hxV, fun y hyV hxy => hxmin y hyV (ReachE_mono (fun _ hm => List.mem_cons_of_mem _ hm) hxy)⟩
        have hne : x ≠ rv := fun heq => by
          subst heq
          have := hxmin ru hruV hrurv_e
          omega
        exact ⟨hxmin_old, hne⟩
      · intro ⟨⟨_, hxmin_old⟩, hxne⟩
        refine ⟨hxV, ?_⟩
        intro y hyV hxy'
        rcases ReachE_cons_split hxy' with hxy | ⟨hxS, hSiy⟩ | ⟨hxSi, hSy⟩
        · exact hxmin_old y hyV hxy
        · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · -- x connected to u=S -> ru; y connected to v=sInsert S i -> rv
            have hxru : ReachE es x ru := ReachE_trans hxS huru
            have hrvy : ReachE es rv y := ReachE_trans (ReachE_symm hvrv) hSiy
            have h1 := hxmin_old ru hruV hxru
            have h2 := hrvmin.2 y hyV hrvy
            omega
          · -- x connected to v=S -> rv! So x = rv, contra!
            have hxrv : ReachE es x rv := ReachE_trans hxS hvrv
            have hrvy : ReachE es ru y := ReachE_trans (ReachE_symm huru) hSiy
            have h1 := hxmin_old rv hrvV hxrv
            have h2 := hrvmin.2 x hxV (ReachE_symm hxrv)
            have hxeq : x = rv := idxOf_inj hxV hrvV (by omega)
            exact False.elim (hxne hxeq)
        · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hxrv : ReachE es x rv := ReachE_trans hxSi hvrv
            have h1 := hxmin_old rv hrvV hxrv
            have h2 := hrvmin.2 x hxV (ReachE_symm hxrv)
            exact False.elim (hxne (idxOf_inj hxV hrvV (by omega)))
          · have hxru : ReachE es x ru := ReachE_trans hxSi huru
            have hrvy : ReachE es rv y := ReachE_trans (ReachE_symm hvrv) hSy
            have h1 := hxmin_old ru hruV hxru
            have h2 := hrvmin.2 y hyV hrvy
            omega
    unfold numReps
    exact countP_dec_one_drop V hnd (isMinRep V es) (isMinRep V es') _ _ rv hrvV hrvmin hiff
  by_cases hlt : idxOf V r1 < idxOf V r2
  · exact drop_case S (sInsert S i) r1 r2 hr1V hr2V hSr1 hSir2 hr1min hr2min hlt (Or.inl ⟨rfl, rfl⟩)
  · exact drop_case (sInsert S i) S r2 r1 hr2V hr1V hSir2 hSr1 hr2min hr1min (by omega) (Or.inr ⟨rfl, rfl⟩)

theorem numReps_nil {n : Nat} {V : List (SetN n)} :
    numReps V [] = V.length := by
  classical
  have hall : ∀ X ∈ V, isMinRep V [] X := fun X hXV =>
    ⟨hXV, fun Y hYV hXY => by
      have : X = Y := by
        induction hXY with
        | refl => rfl
        | step_fwd _ hm _ => cases hm
        | step_bwd _ hm _ => cases hm
      subst this; exact Nat.le_refl _⟩
  unfold numReps
  have : V.countP (fun X => decide (isMinRep V [] X)) = V.countP (fun _ => true) := by
    apply List.countP_congr
    intro X hX; simp [hall X hX]
  rw [this]; simp

theorem numReps_pos {n : Nat} {V : List (SetN n)} (hne : V ≠ []) (es : List (Fin n × SetN n)) :
    1 ≤ numReps V es := by
  classical
  cases V with
  | nil => exact False.elim (hne rfl)
  | cons v0 vs =>
    have hv0 : isMinRep (v0 :: vs) es v0 :=
      ⟨List.mem_cons_self, fun _ _ _ => by simp [idxOf]⟩
    unfold numReps
    rw [List.countP_cons]; simp [hv0]

theorem forest_edges_le {n : Nat} {V : List (SetN n)} (hnd : V.Nodup) (hne : V ≠ [])
    (es : List (Fin n × SetN n)) (hcolors : (es.map Prod.fst).Nodup)
    (hmem : ∀ e ∈ es, e.2 ∈ V ∧ e.2 e.1 = false ∧ sInsert e.2 e.1 ∈ V) :
    es.length + 1 ≤ V.length := by
  have heq : numReps V es + es.length = V.length := by
    induction es with
    | nil => simp [numReps_nil]
    | cons e rest ih =>
      simp only [List.map_cons, List.nodup_cons] at hcolors
      have ⟨hni, hrest_nd⟩ := hcolors
      have ⟨hSV, hSf, hSiV⟩ := hmem e List.mem_cons_self
      have hdisc : ¬ ReachE rest e.2 (sInsert e.2 e.1) := by
        intro hr
        have heq_c := ReachE_preserves_coord (i := e.1)
          (fun e' he' heq => hni (by rw [← heq]; exact List.mem_map_of_mem (f := Prod.fst) he')) hr
        rw [hSf, sInsert_self_true] at heq_c
        cases heq_c
      have hdrop := numReps_cons_drop hnd hSV hSiV hdisc
      have hih := ih hrest_nd (fun e' he' => hmem e' (List.mem_cons_of_mem _ he'))
      change numReps V ((e.1, e.2) :: rest) + 1 = numReps V rest at hdrop
      rw [List.length_cons]
      have heeq : (e.1, e.2) = e := Prod.eta e
      rw [heeq] at hdrop
      omega
  have hpos := numReps_pos hne es
  omega

-- ============================================================================
-- Section 9: Main theorems (sat*(n, N) >= (n + 6) / 2, and exact upper bound 2n)
-- ============================================================================

-- Filter-partition helper for Fin n list lengths
theorem count_filter_add {α : Type} (l : List α) (P : α → Prop) [DecidablePred P] :
    (l.filter (fun x => decide (P x))).length + (l.filter (fun x => decide (¬ P x))).length = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.filter_cons, List.filter_cons, List.length_cons]
    have hfeq : xs.filter (fun y => decide (¬ P y)) = xs.filter (fun y => !decide (P y)) := by
      apply List.filter_congr; intro y _; by_cases hy : P y <;> simp [hy]
    by_cases hx : P x
    · have hnp : ¬ ¬ P x := fun hn => hn hx
      simp [decide_eq_true hx, decide_eq_false hnp, ← hfeq]; omega
    · simp [decide_eq_false hx, decide_eq_true hx, ← hfeq]; omega

theorem length_le_of_inj_into {α β : Type} [DecidableEq β] {l1 : List α} {l2 : List β}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (f : α → β)
    (hmem : ∀ x ∈ l1, f x ∈ l2)
    (hinj : ∀ x ∈ l1, ∀ y ∈ l1, f x = f y → x = y) :
    l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons a as ih =>
    have ⟨hani, has⟩ := List.nodup_cons.mp h1
    have hfa : f a ∈ l2 := hmem a List.mem_cons_self
    have hsub : ∀ x ∈ as, f x ∈ l2.erase (f a) := by
      intro x hx
      have hne : f x ≠ f a := fun heq =>
        hani (hinj x (List.mem_cons_of_mem a hx) a List.mem_cons_self heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hmem x (List.mem_cons_of_mem a hx))
    have hih := ih has (nodup_erase_ok _ h2) hsub
      (fun x hx y hy heq => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) heq)
    have her : (l2.erase (f a)).length + 1 = l2.length := length_erase_pos hfa
    simp only [List.length_cons]; omega

/-- Key single-direction lemma: given a universal point `M ∈ G` with `|M| ≤ n - 2`,
    there exist `good⁺, bad⁺ ⊆ [n] \ M` (disjoint, partitioning `[n] \ M`) such that:
    - every `i ∈ good⁺` has an `i`-edge `(S_i, S_i ∪ {i})` inside `G`, and
    - `bad⁺.length ≤ U.length`. -/
theorem one_side_split {n : Nat} (hn : 2 ≤ n) {F : List (SetN n)} (hs : isNSaturated F)
    {X0 M : SetN n} (hMG : M ∈ compList F X0)
    (hMcomp : ∀ W ∈ compList F X0, comp M W)
    (hMle : sCard M ≤ n - 2) :
    ∃ (good bad : List (Fin n)),
      good.Nodup ∧ bad.Nodup ∧
      (∀ i ∈ good, M i = false) ∧
      (∀ i ∈ bad, M i = false) ∧
      (∀ i : Fin n, i ∈ good → i ∈ bad → False) ∧
      (∀ i : Fin n, M i = false → i ∈ good ∨ i ∈ bad) ∧
      (∀ i ∈ good, ∃ S ∈ compList F X0, S i = false ∧ sInsert S i ∈ compList F X0) ∧
      good.length + bad.length + sCard M = n ∧
      bad.length ≤ (outList F (compList F X0)).length := by
  classical
  let G := compList F X0
  let U := outList F G
  let outM := (List.finRange n).filter (fun i => decide (M i = false))
  have houtM_nd : outM.Nodup := nodup_filter_ok _ (List.nodup_finRange n)
  have houtM_len : outM.length + sCard M = n := by
    have h1 := count_filter_add (List.finRange n) (fun i => M i = false)
    have h2 : ((List.finRange n).filter (fun i => decide (¬ M i = false))).length = sCard M := by
      unfold sCard listCard
      rw [List.countP_eq_length_filter]
      congr 1; apply List.filter_congr; intro i _
      cases M i <;> simp
    rw [h2, List.length_finRange] at h1
    exact h1
  let isBad : Fin n → Prop := fun i => sInsert M i ∉ F ∧ isMaxN F (sInsert M i)
  let good := outM.filter (fun i => decide (¬ isBad i))
  let bad := outM.filter (fun i => decide (isBad i))
  have hgood_nd : good.Nodup := nodup_filter_ok _ houtM_nd
  have hbad_nd : bad.Nodup := nodup_filter_ok _ houtM_nd
  have hsum : good.length + bad.length = outM.length := by
    have h := count_filter_add outM isBad
    rw [Nat.add_comm] at h
    exact h
  have hgood_edge : ∀ i ∈ good, ∃ S ∈ G, S i = false ∧ sInsert S i ∈ G := by
    intro i hi
    have ⟨hiO, hnotbad⟩ : i ∈ outM ∧ ¬ isBad i := by simpa [good] using hi
    have hMi : M i = false := by simpa [outM] using hiO
    have hneF : sInsert M i ≠ sFull n := by
      intro heq
      have h1 := sCard_insert hMi
      rw [heq, sCard_full] at h1
      omega
    exact prop_main_in_G hs hMG hMcomp hMi hneF hnotbad
  have hwit : ∀ i ∈ bad, ∃ X ∈ U, ssub X (sInsert M i) ∧ inc M X ∧ X i = true := by
    intro i hi
    have ⟨hiO, hbad⟩ : i ∈ outM ∧ isBad i := by simpa [bad] using hi
    have hMi : M i = false := by simpa [outM] using hiO
    exact bad_plus_witness hs hMG hMcomp hMi hbad.1 hbad.2
  let f : Fin n → SetN n := fun i =>
    if h : i ∈ bad then Classical.choose (hwit i h) else sEmpty n
  have hf_mem : ∀ i ∈ bad, f i ∈ U := by
    intro i hi; simp only [f, hi, ↓reduceDIte]
    exact (Classical.choose_spec (hwit i hi)).1
  have hf_inj : ∀ i ∈ bad, ∀ j ∈ bad, f i = f j → i = j := by
    intro i hi j hj heq
    have hspec_i := Classical.choose_spec (hwit i hi)
    have hspec_j := Classical.choose_spec (hwit j hj)
    simp only [f, hi, hj, ↓reduceDIte] at heq
    have hXi : (Classical.choose (hwit j hj)) i = true := by
      rw [← heq]; exact hspec_i.2.2.2
    have hsub_j := hspec_j.2.1.1 i hXi
    have hMi : M i = false := by simpa [outM] using (by simpa [bad] using hi : i ∈ outM ∧ _).1
    by_cases hij : i = j
    · exact hij
    · exfalso; simp [sInsert, hij, hMi] at hsub_j
  have hbad_le : bad.length ≤ U.length :=
    length_le_of_inj_into hbad_nd (outList_nodup hs.1) f hf_mem hf_inj
  refine ⟨good, bad, hgood_nd, hbad_nd, ?_, ?_, ?_, ?_, hgood_edge, by omega, hbad_le⟩
  · intro i hi; exact (by simpa [outM] using (by simpa [good] using hi : i ∈ outM ∧ _).1)
  · intro i hi; exact (by simpa [outM] using (by simpa [bad] using hi : i ∈ outM ∧ _).1)
  · intro i hg hb
    have hnb : ¬ isBad i := (by simpa [good] using hg : i ∈ outM ∧ _).2
    have hbi : isBad i := (by simpa [bad] using hb : i ∈ outM ∧ _).2
    exact hnb hbi
  · intro i hMi
    have hiO : i ∈ outM := by simp [outM, List.mem_finRange i, hMi]
    by_cases hb : isBad i
    · exact Or.inr (by simp [bad, hiO, hb])
    · exact Or.inl (by simp [good, hiO, hb])

/-- Main component-aware theorem:
    For all `n ≥ 3` and every N-saturated family `F` on `[n]`, there exists an
    inner element `X0 ∈ F \ {∅, [n]}` whose component `G = compList F X0`
    satisfies `1 ≤ |G|`, `|G| + 2 ≤ |F|`, and `n + |G| + 5 ≤ 2 * |F|`.
    (In particular, `2 * |F| ≥ n + 6`, and if `F \ {∅, [n]}` is connected so
    `|F| = |G| + 2`, then `|F| ≥ n + 3`.) -/
theorem sat_N_ge_half_n_G_add_5 {n : Nat} (hn : 3 ≤ n) {F : List (SetN n)}
    (hs : isNSaturated F) :
    ∃ X0 ∈ innerList F,
      1 ≤ (compList F X0).length ∧
      (compList F X0).length + 2 ≤ F.length ∧
      n + (compList F X0).length + 5 ≤ 2 * F.length := by
  classical
  obtain ⟨X0, hX0⟩ := inner_exists hn hs
  obtain ⟨M, hMG, M', hM'G', hMcomp, hM'comp, hM_sub_N0⟩ := exists_universal_pair hs hX0
  let G := compList F X0
  let U := outList F G
  have hFlen : F.length = G.length + U.length + 2 := length_eq_G_add_U_add_2 (by omega) hs X0
  have hGne : G ≠ [] := fun heq => by
    have hm : M ∈ G := hMG
    rw [heq] at hm; cases hm
  have hGpos : 1 ≤ G.length := by
    cases hG : G with
    | nil => exact False.elim (hGne hG)
    | cons _ _ => simp
  have hGnd : G.Nodup := compList_nodup hs.1 X0
  refine ⟨X0, hX0, hGpos, by change G.length + 2 ≤ F.length; omega, ?_⟩
  have hMpos : 1 ≤ sCard M := by
    by_cases h0 : sCard M = 0
    · exact False.elim (compList_ne_empty hMG (sCard_eq_zero_imp h0))
    · omega
  have hM'pos : 1 ≤ sCard M' := by
    by_cases h0 : sCard M' = 0
    · exact False.elim (compList_ne_empty hM'G' (sCard_eq_zero_imp h0))
    · omega
  have hM_add_M' : sCard M + sCard M' ≤ n := by
    have h1 := sCard_mono hM_sub_N0
    have h2 := sCard_compl_add M'
    omega
  -- Helper: when |M| = 1 (and n >= 3), |F| >= n + 2 => 2*|F| >= 2n + 4 >= n + |G| + 5?
  -- Note when |M| = 1: |G| - 1 + |U| >= n - 1, so |F| >= n + 2 AND |U| >= n - |G|,
  -- hence 2*|F| = 2*|G| + 2*|U| + 4 >= n + |G| + 5 whenever |F| >= n + 2 and |G| <= n - 1;
  -- if |G| >= n, then 2*|F| = 2*|G| + 2*|U| + 4 >= |G| + n + 4, and if U = empty then
  -- [n] \ {m} is uncovered (impossible!), so |U| >= 1, giving 2*|F| >= n + |G| + 6!
  have single_case : ∀ (F1 : List (SetN n)) (X1 M1 : SetN n),
      isNSaturated F1 → M1 ∈ compList F1 X1 →
      (∀ W ∈ compList F1 X1, comp M1 W) →
      sCard M1 = 1 →
      n + (compList F1 X1).length + 5 ≤ 2 * F1.length := by
    intro F1 X1 M1 hs1 hM1G hM1comp hcard1
    have hM1le : sCard M1 ≤ n - 2 := by omega
    obtain ⟨good, bad, hgood_nd, _, _, _, _, _, hgood_e, hsum, hbad_le⟩ :=
      one_side_split (by omega) hs1 hM1G hM1comp hM1le
    let G1 := compList F1 X1
    let U1 := outList F1 G1
    have hG1ne : G1 ≠ [] := fun heq => by
      have hm : M1 ∈ G1 := hM1G
      rw [heq] at hm; cases hm
    let es : List (Fin n × SetN n) :=
      good.map (fun i =>
        if h : i ∈ good then (i, Classical.choose (hgood_e i h)) else (i, sEmpty n))
    have hmap_fst : es.map Prod.fst = good := by
      simp only [es, List.map_map]
      have hcongr : good.map (Prod.fst ∘ fun i => if h : i ∈ good then (i, Classical.choose (hgood_e i h)) else (i, sEmpty n)) =
             good.map id := by
        apply List.map_congr_left
        intro i hi; simp [hi]
      exact hcongr.trans (List.map_id good)
    have hmem_es : ∀ e ∈ es, e.2 ∈ G1 ∧ e.2 e.1 = false ∧ sInsert e.2 e.1 ∈ G1 := by
      intro e he
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
      simp only [hi, ↓reduceDIte]
      exact Classical.choose_spec (hgood_e i hi)
    have hfor := forest_edges_le (compList_nodup hs1.1 X1) hG1ne es (by rw [hmap_fst]; exact hgood_nd) hmem_es
    have heslen : es.length = good.length := by simp [es]
    have hF1len : F1.length = G1.length + U1.length + 2 := length_eq_G_add_U_add_2 (by omega) hs1 X1
    have hb_le : bad.length ≤ U1.length := hbad_le
    -- Show U1.length >= 1: if U1 = [], then every W ∈ G1 contains m (where M1 = {m}),
    -- so [n] \ {m} is not in F1 and is incomparable to every W ∈ G1, contradicting saturation!
    have hU1pos : 1 ≤ U1.length := by
      by_cases h0 : U1.length = 0
      · exfalso
        obtain ⟨m, rfl⟩ := sCard_eq_one_imp hcard1
        let W := sCompl (sSingle m)
        have hWm : W m = false := by simp [W, sCompl, sSingle_true]
        have hWneE : W ≠ sEmpty n := by
          by_cases hm0 : m.val = 0
          · apply ne_empty_of_true (i := ⟨1, by omega⟩)
            have hne : (⟨1, by omega⟩ : Fin n) ≠ m := fun heq => by
              have hv : (1 : Nat) = m.val := congrArg Fin.val heq; omega
            simp [W, sCompl, sSingle_false hne]
          · apply ne_empty_of_true (i := ⟨0, by omega⟩)
            have hne : (⟨0, by omega⟩ : Fin n) ≠ m := fun heq => by
              have hv : (0 : Nat) = m.val := congrArg Fin.val heq; omega
            simp [W, sCompl, sSingle_false hne]
        have hWneF : W ≠ sFull n := ne_full_of_false hWm
        have hW_nmem : W ∉ F1 := by
          intro hWF
          by_cases hWG : W ∈ G1
          · rcases hM1comp W hWG with h1 | h2
            · have := h1 m (sSingle_true m); rw [hWm] at this; cases this
            · have : sSingle m = W := by
                have := h2
                -- W ⊆ {m} and W ≠ ∅ => W = {m}, contradicting W m = false!
                have hWe : ∃ k, W k = true := by
                  rcases not_sub_exists (fun h => hWneE (sub_antisymm h (sub_empty W))) with ⟨k, hk, _⟩
                  exact ⟨k, hk⟩
                obtain ⟨k, hWk⟩ := hWe
                have hsk := h2 k hWk
                have hkm : k = m := by
                  by_cases h : k = m
                  · exact h
                  · rw [sSingle_false h] at hsk; cases hsk
                rw [hkm, hWm] at hWk; cases hWk
              rw [← this, sSingle_true] at hWm; cases hWm
          · have hWU : W ∈ U1 := mem_outList.mpr ⟨hWF, hWneE, hWneF, hWG⟩
            have : 0 < U1.length := List.length_pos_of_mem hWU
            omega
        have hW_inc : ∀ X ∈ F1, X ≠ sEmpty n → X ≠ sFull n → inc W X := by
          intro X hXF hXE hXFl
          have hXG : X ∈ G1 := by
            by_cases hG : X ∈ G1
            · exact hG
            · exfalso
              have hXU : X ∈ U1 := mem_outList.mpr ⟨hXF, hXE, hXFl, hG⟩
              have : 0 < U1.length := List.length_pos_of_mem hXU
              omega
          have hXm : X m = true := by
            rcases hM1comp X hXG with h1 | h2
            · exact h1 m (sSingle_true m)
            · rcases not_sub_exists (fun h => hXE (sub_antisymm h (sub_empty X))) with ⟨k, hXk, _⟩
              have hsk := h2 k hXk
              have hkm : k = m := by
                by_cases h : k = m
                · exact h
                · rw [sSingle_false h] at hsk; cases hsk
              rwa [← hkm]
          constructor
          · intro hWX
            obtain ⟨k, _, hXk⟩ := not_sub_exists (fun h => hXFl (sub_antisymm (sub_full X) h))
            have hkm : k ≠ m := fun heq => by rw [heq, hXm] at hXk; cases hXk
            have hWk : W k = true := by simp [W, sCompl, sSingle_false hkm]
            have := hWX k hWk; rw [hXk] at this; cases this
          · intro hXW
            have := hXW m hXm; rw [hWm] at this; cases this
        obtain ⟨a, b, c, d, ha, hb, hc, hd, hN⟩ := hs1.2.2 W hW_nmem
        have hnoE := isN_no_empty hN
        have hnoF := isN_no_full hN
        rcases List.mem_cons.mp ha with rfl | haF
        · rcases List.mem_cons.mp hc with heq | hcF
          · exact ssub_ne hN.1 heq.symm
          · exact (hW_inc c hcF hnoE.2.2.1 hnoF.2.2.1).1 hN.1.1
        · rcases List.mem_cons.mp hb with rfl | hbF
          · rcases List.mem_cons.mp hc with heq | hcF
            · exact ssub_ne hN.2.1 heq.symm
            · exact (hW_inc c hcF hnoE.2.2.1 hnoF.2.2.1).1 hN.2.1.1
          · rcases List.mem_cons.mp hc with rfl | hcF
            · exact (hW_inc a haF hnoE.1 hnoF.1).2 hN.1.1
            · rcases List.mem_cons.mp hd with rfl | hdF
              · exact (hW_inc b hbF hnoE.2.1 hnoF.2.1).2 hN.2.2.1.1
              · exact not_isN_of_free hs1.2.1 haF hbF hcF hdF hN
      · omega
    change es.length + 1 ≤ G1.length at hfor
    change n + G1.length + 5 ≤ 2 * F1.length
    omega
  by_cases hM1 : sCard M = 1
  · exact single_case F X0 M hs hMG hMcomp hM1
  · by_cases hM'1 : sCard M' = 1
    · have hs' := isNSaturated_map_sCompl hs
      have h := single_case (F.map sCompl) (sCompl X0) M' hs' hM'G' hM'comp hM'1
      rw [List.length_map, compList_length_sCompl hs.1 X0] at h
      exact h
    · have hMle : sCard M ≤ n - 2 := by omega
      have hM'le : sCard M' ≤ n - 2 := by omega
      obtain ⟨good1, bad1, hgood1_nd, _, hgood1_M, _, _, _, hgood1_e, hsum1, hbad1_le⟩ :=
        one_side_split (by omega) hs hMG hMcomp hMle
      have hs' := isNSaturated_map_sCompl hs
      obtain ⟨good2, bad2, hgood2_nd, hbad2_nd, hgood2_M', _, hgood2_disj, hgood2_part, hgood2_e, hsum2, hbad2_le⟩ :=
        one_side_split (by omega) hs' hM'G' hM'comp hM'le
      have hgood2_in_G : ∀ j ∈ good2, ∃ S ∈ G, S j = false ∧ sInsert S j ∈ G := by
        intro j hj
        obtain ⟨S', hS'G', hS'j, hS'jG'⟩ := hgood2_e j hj
        refine ⟨sCompl (sInsert S' j), (compList_map_sCompl _).mp (by simpa [sCompl_invol] using hS'jG'),
          ?_, ?_⟩
        · simp [sCompl, sInsert_self_true]
        · have heq : sInsert (sCompl (sInsert S' j)) j = sCompl S' := by
            rw [sCompl_insert]
            apply sExt; intro k
            by_cases hk : k = j <;> simp [sInsert, sErase, sCompl, hk, hS'j]
          rw [heq]
          exact (compList_map_sCompl _).mp (by simpa [sCompl_invol] using hS'G')
      let good2M := good2.filter (fun j => decide (M j = true))
      have hgood2M_nd : good2M.Nodup := nodup_filter_ok _ hgood2_nd
      have hgood2M_len : sCard M ≤ good2M.length + bad2.length := by
        let inM := (List.finRange n).filter (fun j => decide (M j = true))
        have hinM_nd : inM.Nodup := nodup_filter_ok _ (List.nodup_finRange n)
        have hinM_len : inM.length = sCard M := by
          unfold sCard listCard; rw [List.countP_eq_length_filter]
          rfl
        have hsub : ∀ j ∈ inM, j ∈ good2M ++ bad2 := by
          intro j hj
          have hMj : M j = true := by simpa [inM] using hj
          have hN0j : sCompl M' j = true := hM_sub_N0 j hMj
          have hM'j : M' j = false := by simp [sCompl] at hN0j; exact hN0j
          rcases hgood2_part j hM'j with hg | hb
          · exact List.mem_append_left _ (by simp [good2M, hg, hMj])
          · exact List.mem_append_right _ hb
        have hdisj : (good2M ++ bad2).Nodup :=
          List.nodup_append.mpr ⟨hgood2M_nd, hbad2_nd, fun a ha b hb heq =>
            hgood2_disj a (List.mem_filter.mp ha).1 (heq ▸ hb)⟩
        have hlen := length_le_of_inj_into hinM_nd hdisj id hsub (fun _ _ _ _ h => h)
        rw [List.length_append, hinM_len] at hlen
        exact hlen
      let colors := good1 ++ good2M
      have hcol_nd : colors.Nodup := List.nodup_append.mpr ⟨hgood1_nd, hgood2M_nd, fun a ha b hb heq => by
        subst heq
        have h1 : M a = false := hgood1_M a ha
        have h2 : M a = true := (by simpa [good2M] using hb : a ∈ good2 ∧ M a = true).2
        rw [h1] at h2; cases h2⟩
      have hcol_e : ∀ k ∈ colors, ∃ S ∈ G, S k = false ∧ sInsert S k ∈ G := fun k hk => by
        rcases List.mem_append.mp hk with h1 | h2
        · exact hgood1_e k h1
        · exact hgood2_in_G k (List.mem_filter.mp h2).1
      let es : List (Fin n × SetN n) :=
        colors.map (fun k =>
          if h : k ∈ colors then (k, Classical.choose (hcol_e k h)) else (k, sEmpty n))
      have hmap_fst : es.map Prod.fst = colors := by
        simp only [es, List.map_map]
        have hcongr : colors.map (Prod.fst ∘ fun k => if h : k ∈ colors then (k, Classical.choose (hcol_e k h)) else (k, sEmpty n)) =
               colors.map id := by
          apply List.map_congr_left
          intro k hk; simp [hk]
        exact hcongr.trans (List.map_id colors)
      have hmem_es : ∀ e ∈ es, e.2 ∈ G ∧ e.2 e.1 = false ∧ sInsert e.2 e.1 ∈ G := by
        intro e he
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
        simp only [hk, ↓reduceDIte]
        exact Classical.choose_spec (hcol_e k hk)
      have hfor := forest_edges_le hGnd hGne es (by rw [hmap_fst]; exact hcol_nd) hmem_es
      have heslen : es.length = good1.length + good2M.length := by
        simp [es, colors, List.length_append]
      have hU'_len : (outList (F.map sCompl) (compList (F.map sCompl) (sCompl X0))).length = U.length := by
        have h1 := length_eq_G_add_U_add_2 (by omega) hs' (sCompl X0)
        rw [List.length_map, compList_length_sCompl hs.1 X0] at h1
        change F.length = G.length + _ + 2 at h1
        omega
      have hb1_le : bad1.length ≤ U.length := hbad1_le
      have hb2_le : bad2.length ≤ U.length := by rw [← hU'_len]; exact hbad2_le
      change n + G.length + 5 ≤ 2 * F.length
      omega

/-- Headline theorem: for all `n ≥ 3` and every N-saturated family `F` on `[n]`,
    `n + 6 ≤ 2 * |F|` (i.e., `sat*(n, N) ≥ ceil((n + 6) / 2)`), a 2x unconditional
    improvement over Ivan and Wang (2025, `arXiv:2511.08965v2`, `(n + 6) / 4`). -/
theorem sat_N_ge_half_n_add_3 {n : Nat} (hn : 3 ≤ n) {F : List (SetN n)}
    (hs : isNSaturated F) : n + 6 ≤ 2 * F.length := by
  obtain ⟨_, _, hGpos, _, hbound⟩ := sat_N_ge_half_n_G_add_5 hn hs
  omega

/-- Connected-family corollary: if `F \ {∅, [n]}` is connected (i.e., every pair of
    non-trivial sets in `F` is connected in the comparability graph), then
    `n + 3 ≤ |F|`. -/
theorem connected_sat_N_ge_n_add_3 {n : Nat} (hn : 3 ≤ n) {F : List (SetN n)}
    (hs : isNSaturated F)
    (hconn : ∀ X ∈ innerList F, ∀ Y ∈ innerList F, Reach F X Y) :
    n + 3 ≤ F.length := by
  obtain ⟨X0, hX0, _, _, hbound⟩ := sat_N_ge_half_n_G_add_5 hn hs
  have hFlen := length_eq_G_add_U_add_2 (by omega) hs X0
  have hU0 : (outList F (compList F X0)).length = 0 := by
    cases hU : outList F (compList F X0) with
    | nil => rfl
    | cons W ws =>
      have hWm : W ∈ outList F (compList F X0) := by rw [hU]; exact List.mem_cons_self
      obtain ⟨hWF, hWE, hWFl, hWnG⟩ := mem_outList.mp hWm
      have hWi : W ∈ innerList F := mem_innerList.mpr ⟨hWF, hWE, hWFl⟩
      exact False.elim (hWnG (mem_compList.mpr ⟨hWi, hconn X0 hX0 W hWi⟩))
  omega

end NPosetSat

