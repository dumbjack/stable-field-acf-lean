/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

namespace FirstOrder

namespace Language

/-- A partitioned formula `φ : L.Formula (α ⊕ β)` is *stable* in an `L`-structure `M` if there is
a finite bound `n` such that `M` contains no `n`-element half-graph defined by `φ`. -/
def Formula.IsStableIn {L : Language} {α β : Type*} (φ : L.Formula (α ⊕ β))
    (M : Type*) [L.Structure M] : Prop :=
  ∃ n : ℕ, ¬ ∃ (a : Fin n → α → M) (b : Fin n → β → M),
    ∀ i j : Fin n, φ.Realize (Sum.elim (a i) (b j)) ↔ i ≤ j

/-- An `L`-structure `M` is *model-theoretically stable* if every finitely partitioned formula
`φ : L.Formula (Fin m ⊕ Fin k)` is stable in `M`. -/
def IsStableStructure (L : Language) (M : Type*) [L.Structure M] : Prop :=
  ∀ (m k : ℕ) (φ : L.Formula (Fin m ⊕ Fin k)), φ.IsStableIn M

end Language

namespace Ring

/-- A ring `R` is *model-theoretically stable* if its structure in `Language.ring` (via
`compatibleRingOfRing R`) is stable. -/
def IsStableRing (R : Type*) [Ring R] : Prop :=
  let _ := compatibleRingOfRing R
  Language.ring.IsStableStructure R

end Ring

end FirstOrder

namespace StableFieldConjecture

open FirstOrder FirstOrder.Language

section Ramsey

/-- Infinite 2-color Ramsey theorem on pairs of natural numbers. -/
private theorem exists_homogeneous_of_coloring (c : ℕ → ℕ → Bool) :
    ∃ (f : ℕ → ℕ) (b : Bool), StrictMono f ∧ ∀ i j : ℕ, i < j → c (f i) (f j) = b := by
  have step : ∀ (S : Set ℕ), S.Infinite →
      ∃ (x : ℕ) (b : Bool) (S' : Set ℕ),
        x ∈ S ∧ S'.Infinite ∧ S' ⊆ S ∧ (∀ y ∈ S', x < y ∧ c x y = b) := by
    intro S hS
    obtain ⟨x, hx⟩ := hS.nonempty
    let T := S ∩ {y | x < y}
    have hT : T.Infinite := by
      refine (hS.sdiff (Set.finite_Iic x)).mono ?_
      intro y ⟨hyS, hynle⟩
      exact ⟨hyS, show x < y from lt_of_not_ge hynle⟩
    let Ttrue := T ∩ {y | c x y = true}
    let Tfalse := T ∩ {y | c x y = false}
    have hU : T = Ttrue ∪ Tfalse := by
      ext y
      simp only [Ttrue, Tfalse, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      cases c x y <;> simp
    rw [hU] at hT
    rcases Set.infinite_union.mp hT with h1 | h2
    · exact ⟨x, true, Ttrue, hx, h1, fun y hy => hy.1.1, fun y hy => ⟨hy.1.2, hy.2⟩⟩
    · exact ⟨x, false, Tfalse, hx, h2, fun y hy => hy.1.1, fun y hy => ⟨hy.1.2, hy.2⟩⟩
  let St : ℕ → {S : Set ℕ // S.Infinite} :=
    Nat.rec ⟨Set.univ, Set.infinite_univ⟩ fun _ s =>
      let h := step s.1 s.2
      ⟨(Classical.choose_spec (Classical.choose_spec h)).choose,
       (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).2.1⟩
  let x : ℕ → ℕ := fun n => Classical.choose (step (St n).1 (St n).2)
  let col : ℕ → Bool := fun n =>
    Classical.choose (Classical.choose_spec (step (St n).1 (St n).2))
  have hx_mem : ∀ n, x n ∈ (St n).1 := fun n =>
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (step (St n).1 (St n).2)))).1
  have hSt_sub : ∀ n, (St (n + 1)).1 ⊆ (St n).1 := fun n =>
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (step (St n).1 (St n).2)))).2.2.1
  have hSt_prop : ∀ n y, y ∈ (St (n + 1)).1 → x n < y ∧ c (x n) y = col n := fun n =>
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (step (St n).1 (St n).2)))).2.2.2
  have hSt_anti : ∀ i j, i ≤ j → (St j).1 ⊆ (St i).1 := by
    intro i j hij
    induction hij with
    | refl => exact Set.Subset.rfl
    | @step k _ ih => exact (hSt_sub k).trans ih
  have hx_rel : ∀ i j, i < j → x i < x j ∧ c (x i) (x j) = col i := by
    intro i j hij
    exact hSt_prop i (x j) (hSt_anti (i + 1) j hij (hx_mem j))
  have h_inf : Set.Infinite {n | col n = true} ∨ Set.Infinite {n | col n = false} := by
    rw [← Set.infinite_union]
    have hU : {n | col n = true} ∪ {n | col n = false} = Set.univ := by
      ext n; cases col n <;> simp
    rw [hU]
    exact Set.infinite_univ
  rcases h_inf with hT | hF
  · let g : ℕ → ℕ := Nat.nth (fun n => col n = true)
    have hg_mono : StrictMono g := Nat.nth_strictMono hT
    have hg_mem : ∀ i, col (g i) = true := Nat.nth_mem_of_infinite hT
    refine ⟨x ∘ g, true, ?_, ?_⟩
    · intro i j hij; exact (hx_rel (g i) (g j) (hg_mono hij)).1
    · intro i j hij
      dsimp only [Function.comp_apply]
      rw [(hx_rel (g i) (g j) (hg_mono hij)).2, hg_mem i]
  · let g : ℕ → ℕ := Nat.nth (fun n => col n = false)
    have hg_mono : StrictMono g := Nat.nth_strictMono hF
    have hg_mem : ∀ i, col (g i) = false := Nat.nth_mem_of_infinite hF
    refine ⟨x ∘ g, false, ?_, ?_⟩
    · intro i j hij; exact (hx_rel (g i) (g j) (hg_mono hij)).1
    · intro i j hij
      dsimp only [Function.comp_apply]
      rw [(hx_rel (g i) (g j) (hg_mono hij)).2, hg_mem i]

end Ramsey

section OrderProperty

/-- A binary relation has the infinite strict order property. -/
private def HasStrictOrder {α β : Type*} (R : α → β → Prop) : Prop :=
  ∃ (a : ℕ → α) (b : ℕ → β), ∀ i j : ℕ, R (a i) (b j) ↔ i < j

/-- A binary relation and its flip both lack the infinite strict order property. -/
private def NoOrder {α β : Type*} (R : α → β → Prop) : Prop :=
  ¬ HasStrictOrder R ∧ ¬ HasStrictOrder (flip R)

private lemma hasStrictOrder_compl_imp_flip {α β : Type*} {R : α → β → Prop}
    (h : HasStrictOrder (fun x y => ¬ R x y)) : HasStrictOrder (flip R) := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨fun i => b (i + 1), a, fun i j => ?_⟩
  change R (a j) (b (i + 1)) ↔ i < j
  have hji := hab j (i + 1)
  dsimp only at hji
  constructor
  · intro hR
    by_contra hnot
    exact (hji.mpr (by omega)) hR
  · intro hij
    by_contra hnotR
    have := hji.mp hnotR
    omega

private lemma noOrder_compl {α β : Type*} {R : α → β → Prop}
    (h : NoOrder R) : NoOrder (fun x y => ¬ R x y) := by
  refine ⟨fun hc => h.2 (hasStrictOrder_compl_imp_flip hc), fun hc => h.1 ?_⟩
  have := hasStrictOrder_compl_imp_flip (R := flip R) hc
  simpa [flip] using this

private lemma not_hasStrictOrder_or {α β : Type*} {R₁ R₂ : α → β → Prop}
    (h1 : ¬ HasStrictOrder R₁) (h2 : ¬ HasStrictOrder R₂) :
    ¬ HasStrictOrder (fun x y => R₁ x y ∨ R₂ x y) := by
  classical
  rintro ⟨a, b, hab⟩
  let c : ℕ → ℕ → Bool := fun i j => decide (R₁ (a i) (b j))
  obtain ⟨f, col, hf, hcol⟩ := exists_homogeneous_of_coloring c
  cases col
  · refine h2 ⟨a ∘ f, b ∘ f, fun i j => ?_⟩
    constructor
    · intro hr2
      have := (hab (f i) (f j)).mp (Or.inr hr2)
      exact hf.lt_iff_lt.mp this
    · intro hij
      have hor := (hab (f i) (f j)).mpr (hf hij)
      have hc := hcol i j hij
      simp only [c, decide_eq_false_iff_not] at hc
      exact hor.resolve_left hc
  · refine h1 ⟨a ∘ f, b ∘ f, fun i j => ?_⟩
    constructor
    · intro hr1
      have := (hab (f i) (f j)).mp (Or.inl hr1)
      exact hf.lt_iff_lt.mp this
    · intro hij
      have hc := hcol i j hij
      simp only [c, decide_eq_true_eq] at hc
      exact hc

private lemma noOrder_or {α β : Type*} {R₁ R₂ : α → β → Prop}
    (h1 : NoOrder R₁) (h2 : NoOrder R₂) :
    NoOrder (fun x y => R₁ x y ∨ R₂ x y) :=
  ⟨not_hasStrictOrder_or h1.1 h2.1, not_hasStrictOrder_or h1.2 h2.2⟩

private lemma noOrder_and {α β : Type*} {R₁ R₂ : α → β → Prop}
    (h1 : NoOrder R₁) (h2 : NoOrder R₂) :
    NoOrder (fun x y => R₁ x y ∧ R₂ x y) := by
  have h := noOrder_compl (noOrder_or (noOrder_compl h1) (noOrder_compl h2))
  convert h using 1
  ext x y
  tauto

private lemma noOrder_false {α β : Type*} : NoOrder (fun (_ : α) (_ : β) => False) := by
  refine ⟨?_, ?_⟩ <;> (rintro ⟨_, _, hab⟩; have := (hab 0 1).mpr (by omega); exact this)

private lemma noOrder_true {α β : Type*} : NoOrder (fun (_ : α) (_ : β) => True) := by
  convert noOrder_compl (noOrder_false (α := α) (β := β)) using 1
  simp

private lemma not_hasStrictOrder_mvPoly_zero {M : Type*} [Field M] {m k : ℕ}
    (P : MvPolynomial (Fin m ⊕ Fin k) M) :
    ¬ HasStrictOrder (fun (x : Fin m → M) (y : Fin k → M) =>
      MvPolynomial.eval (Sum.elim x y) P = 0) := by
  rintro ⟨a, b, hab⟩
  let evalL (x : Fin m → M) : MvPolynomial (Fin m ⊕ Fin k) M →ₐ[M] MvPolynomial (Fin k) M :=
    MvPolynomial.aeval (Sum.elim (fun i => MvPolynomial.C (x i)) MvPolynomial.X)
  have heval : ∀ (x : Fin m → M) (y : Fin k → M),
      MvPolynomial.eval y (evalL x P) = MvPolynomial.eval (Sum.elim x y) P := by
    intro x y
    change (MvPolynomial.eval y).comp (evalL x).toRingHom P = MvPolynomial.eval (Sum.elim x y) P
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro c; simp [evalL]
    · intro v; cases v <;> simp [evalL]
  let I : ℕ →o Ideal (MvPolynomial (Fin k) M) :=
    { toFun := fun r => Ideal.span (Set.range fun i : Fin (r + 1) => evalL (a i) P)
      monotone' := by
        intro r s hrs
        apply Ideal.span_mono
        rintro _ ⟨i, rfl⟩
        exact ⟨⟨i.1, lt_of_lt_of_le i.2 (Nat.add_le_add_right hrs 1)⟩, rfl⟩ }
  obtain ⟨r, hr⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance I
  have hmem : evalL (a (r + 1)) P ∈ I r := by
    rw [hr (r + 1) (Nat.le_succ r)]
    exact Ideal.subset_span ⟨⟨r + 1, Nat.lt_succ_self (r + 1)⟩, rfl⟩
  have hkill : I r ≤ RingHom.ker (MvPolynomial.eval (b (r + 1))) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change MvPolynomial.eval (b (r + 1)) (evalL (a i) P) = 0
    rw [heval]
    exact (hab i (r + 1)).mpr i.2
  have hzero : MvPolynomial.eval (b (r + 1)) (evalL (a (r + 1)) P) = 0 := hkill hmem
  rw [heval] at hzero
  exact absurd ((hab (r + 1) (r + 1)).mp hzero) (lt_irrefl _)

private lemma noOrder_mvPoly_zero {M : Type*} [Field M] {m k : ℕ}
    (P : MvPolynomial (Fin m ⊕ Fin k) M) :
    NoOrder (fun (x : Fin m → M) (y : Fin k → M) =>
      MvPolynomial.eval (Sum.elim x y) P = 0) := by
  refine ⟨not_hasStrictOrder_mvPoly_zero P, ?_⟩
  let Q : MvPolynomial (Fin k ⊕ Fin m) M := MvPolynomial.rename (Equiv.sumComm (Fin m) (Fin k)) P
  have hQ : ∀ (y : Fin k → M) (x : Fin m → M),
      MvPolynomial.eval (Sum.elim y x) Q = MvPolynomial.eval (Sum.elim x y) P := by
    intro y x
    simp only [Q, MvPolynomial.eval_rename]
    have hcomp : Sum.elim y x ∘ ⇑(Equiv.sumComm (Fin m) (Fin k)) = Sum.elim x y := by
      funext v; cases v <;> rfl
    rw [hcomp]
  have hnot := not_hasStrictOrder_mvPoly_zero Q
  intro ⟨a, b, hab⟩
  exact hnot ⟨a, b, fun i j => by dsimp only; rw [hQ]; exact hab i j⟩

private lemma noOrder_of_basicConstructible {M : Type*} [Field M] {m k : ℕ}
    (C : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial (Fin m ⊕ Fin k) M)) :
    NoOrder (fun (x : Fin m → M) (y : Fin k → M) =>
      (∀ i : Fin C.n, MvPolynomial.eval (Sum.elim x y) (C.g i) = 0) ∧
      MvPolynomial.eval (Sum.elim x y) C.f ≠ 0) := by
  have hall : NoOrder (fun (x : Fin m → M) (y : Fin k → M) =>
      ∀ i : Fin C.n, MvPolynomial.eval (Sum.elim x y) (C.g i) = 0) := by
    have : ∀ (s : Finset (Fin C.n)),
        NoOrder (fun (x : Fin m → M) (y : Fin k → M) =>
          ∀ i ∈ s, MvPolynomial.eval (Sum.elim x y) (C.g i) = 0) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simpa using noOrder_true
      | @insert a s _ ih =>
        have h1 := noOrder_and (noOrder_mvPoly_zero (C.g a)) ih
        convert h1 using 1
        ext x y; simp
    simpa using this Finset.univ
  exact noOrder_and hall (noOrder_compl (noOrder_mvPoly_zero C.f))

private lemma noOrder_of_constructibleSetData {M : Type*} [Field M] {m k : ℕ}
    (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial (Fin m ⊕ Fin k) M)) :
    NoOrder (fun (x : Fin m → M) (y : Fin k → M) =>
      ∃ C ∈ S, (∀ i : Fin C.n, MvPolynomial.eval (Sum.elim x y) (C.g i) = 0) ∧
      MvPolynomial.eval (Sum.elim x y) C.f ≠ 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using noOrder_false
  | @insert C S _ ih =>
    have h1 := noOrder_or (noOrder_of_basicConstructible C) ih
    convert h1 using 1
    ext x y; simp

end OrderProperty

section ConstructibleDefinability

private noncomputable def evalPt {M : Type*} [Field M] {n : ℕ} (a : Fin n → M) :
    PrimeSpectrum (MvPolynomial (Fin n) M) :=
  ⟨RingHom.ker (MvPolynomial.eval a), RingHom.ker_isPrime _⟩

private lemma mem_evalPt_iff {M : Type*} [Field M] {n : ℕ} (a : Fin n → M)
    (f : MvPolynomial (Fin n) M) :
    f ∈ (evalPt a).asIdeal ↔ MvPolynomial.eval a f = 0 :=
  Iff.rfl

private def IsZariskiConstr {M : Type*} [Field M] {n : ℕ} (S : Set (Fin n → M)) : Prop :=
  ∃ C : Set (PrimeSpectrum (MvPolynomial (Fin n) M)),
    Topology.IsConstructible C ∧ ∀ a : Fin n → M, a ∈ S ↔ evalPt a ∈ C

private lemma isZariskiConstr_zero {M : Type*} [Field M] {n : ℕ}
    (P : MvPolynomial (Fin n) M) :
    IsZariskiConstr {a : Fin n → M | MvPolynomial.eval a P = 0} := by
  refine ⟨PrimeSpectrum.zeroLocus {P}, ?_, ?_⟩
  · have hcompl := (PrimeSpectrum.isRetrocompact_zeroLocus_compl (Set.finite_singleton P)).isConstructible
      (isOpen_compl_iff.mpr (PrimeSpectrum.isClosed_zeroLocus {P}))
    simpa using hcompl.compl
  · intro a
    simp [PrimeSpectrum.mem_zeroLocus, mem_evalPt_iff]

private lemma isZariskiConstr_compl {M : Type*} [Field M] {n : ℕ} {S : Set (Fin n → M)}
    (hS : IsZariskiConstr S) : IsZariskiConstr Sᶜ := by
  obtain ⟨C, hC, hmem⟩ := hS
  exact ⟨Cᶜ, hC.compl, fun a => by simp [hmem]⟩

private lemma isZariskiConstr_inter {M : Type*} [Field M] {n : ℕ} {S₁ S₂ : Set (Fin n → M)}
    (h1 : IsZariskiConstr S₁) (h2 : IsZariskiConstr S₂) : IsZariskiConstr (S₁ ∩ S₂) := by
  obtain ⟨C₁, hC₁, hm1⟩ := h1
  obtain ⟨C₂, hC₂, hm2⟩ := h2
  exact ⟨C₁ ∩ C₂, hC₁.inter hC₂, fun a => by simp [hm1, hm2]⟩

private lemma isZariskiConstr_union {M : Type*} [Field M] {n : ℕ} {S₁ S₂ : Set (Fin n → M)}
    (h1 : IsZariskiConstr S₁) (h2 : IsZariskiConstr S₂) : IsZariskiConstr (S₁ ∪ S₂) := by
  obtain ⟨C₁, hC₁, hm1⟩ := h1
  obtain ⟨C₂, hC₂, hm2⟩ := h2
  exact ⟨C₁ ∪ C₂, hC₁.union hC₂, fun a => by simp [hm1, hm2]⟩

private lemma isZariskiConstr_false {M : Type*} [Field M] {n : ℕ} :
    IsZariskiConstr (∅ : Set (Fin n → M)) :=
  ⟨∅, Topology.IsConstructible.empty, fun _ => by simp⟩

private lemma isZariskiConstr_exists {M : Type*} [Field M] [IsAlgClosed M] {n : ℕ}
    {S : Set (Fin (n + 1) → M)} (hS : IsZariskiConstr S) :
    IsZariskiConstr {a : Fin n → M | ∃ c : M, Fin.cons c a ∈ S} := by
  obtain ⟨C, hC, hmem⟩ := hS
  let e : MvPolynomial (Fin (n + 1)) M ≃ₐ[M] Polynomial (MvPolynomial (Fin n) M) :=
    MvPolynomial.finSuccEquiv M n
  let C' : Set (PrimeSpectrum (Polynomial (MvPolynomial (Fin n) M))) :=
    PrimeSpectrum.comap e.toRingHom ⁻¹' C
  have hC' : Topology.IsConstructible C' := by
    let he : PrimeSpectrum (Polynomial (MvPolynomial (Fin n) M)) ≃ₜ
        PrimeSpectrum (MvPolynomial (Fin (n + 1)) M) :=
      { toFun := PrimeSpectrum.comap e.toRingHom
        invFun := PrimeSpectrum.comap e.symm.toRingHom
        left_inv := fun p => by
          ext x
          exact show e (e.symm x) ∈ p.asIdeal ↔ x ∈ p.asIdeal by simp
        right_inv := fun q => by
          ext x
          exact show e.symm (e x) ∈ q.asIdeal ↔ x ∈ q.asIdeal by simp
        continuous_toFun := PrimeSpectrum.continuous_comap _
        continuous_invFun := PrimeSpectrum.continuous_comap _ }
    have heq : C' = he.symm '' C := by
      ext p
      constructor
      · intro hp; exact ⟨he p, hp, he.left_inv p⟩
      · rintro ⟨q, hq, rfl⟩
        change he (he.symm q) ∈ C
        rw [he.apply_symm_apply q]
        exact hq
    rw [heq]
    exact hC.image_of_isClosedEmbedding he.symm.isClosedEmbedding
      (by
        rw [he.symm.surjective.range_eq, Set.compl_univ]
        intro U _ _; simp)
  have hsnoc_eval : ∀ (a : Fin n → M) (c : M) (P : Polynomial (MvPolynomial (Fin n) M)),
      Polynomial.eval c (Polynomial.map (MvPolynomial.eval a) P) =
        MvPolynomial.eval (Fin.cons c a) (e.symm P) := by
    intro a c P
    have hrh : (Polynomial.evalRingHom c).comp (Polynomial.mapRingHom (MvPolynomial.eval a)) =
        (MvPolynomial.eval (Fin.cons c a)).comp e.symm.toRingHom := by
      apply Polynomial.ringHom_ext
      · intro f
        have hcomp : (MvPolynomial.eval (Fin.cons c a)).comp (e.symm.toRingHom.comp Polynomial.C) =
            MvPolynomial.eval a := by
          apply MvPolynomial.ringHom_ext
          · intro r
            change MvPolynomial.eval (Fin.cons c a) (e.symm (Polynomial.C (MvPolynomial.C r))) =
              MvPolynomial.eval a (MvPolynomial.C r)
            have : e.symm (Polynomial.C (MvPolynomial.C r)) = MvPolynomial.C r := by
              rw [AlgEquiv.symm_apply_eq]
              exact (e.commutes r).symm
            rw [this, MvPolynomial.eval_C, MvPolynomial.eval_C]
          · intro i
            change MvPolynomial.eval (Fin.cons c a) (e.symm (Polynomial.C (MvPolynomial.X i))) =
              MvPolynomial.eval a (MvPolynomial.X i)
            have : e.symm (Polynomial.C (MvPolynomial.X i)) = MvPolynomial.X i.succ := by
              rw [AlgEquiv.symm_apply_eq]
              simp [e, MvPolynomial.finSuccEquiv_X_succ]
            rw [this, MvPolynomial.eval_X, MvPolynomial.eval_X, Fin.cons_succ]
        simpa [RingHom.comp_apply] using (congrFun (congrArg DFunLike.coe hcomp) f).symm
      · have hX : e.symm Polynomial.X = MvPolynomial.X 0 := by
          rw [AlgEquiv.symm_apply_eq]
          simp [e, MvPolynomial.finSuccEquiv_X_zero]
        change Polynomial.eval c (Polynomial.map (MvPolynomial.eval a) Polynomial.X) =
          MvPolynomial.eval (Fin.cons c a) (e.symm Polynomial.X)
        rw [Polynomial.map_X, Polynomial.eval_X, hX, MvPolynomial.eval_X, Fin.cons_zero]
    exact congrFun (congrArg DFunLike.coe hrh) P
  refine ⟨PrimeSpectrum.comap Polynomial.C '' C', PrimeSpectrum.isConstructible_comap_C hC', ?_⟩
  intro a
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨PrimeSpectrum.comap e.symm.toRingHom (evalPt (Fin.cons c a)), ?_, ?_⟩
    · change PrimeSpectrum.comap e.toRingHom (PrimeSpectrum.comap e.symm.toRingHom (evalPt (Fin.cons c a))) ∈ C
      have heq : PrimeSpectrum.comap e.toRingHom (PrimeSpectrum.comap e.symm.toRingHom (evalPt (Fin.cons c a))) =
          evalPt (Fin.cons c a) := by
        ext x
        exact show e.symm (e x) ∈ (evalPt (Fin.cons c a)).asIdeal ↔ x ∈ (evalPt (Fin.cons c a)).asIdeal by simp
      rw [heq]
      exact (hmem (Fin.cons c a)).mp hc
    · ext f
      change MvPolynomial.eval (Fin.cons c a) (e.symm (Polynomial.C f)) = 0 ↔ MvPolynomial.eval a f = 0
      rw [← hsnoc_eval a c (Polynomial.C f)]
      simp
  · rintro ⟨p, hpC', hpa⟩
    obtain ⟨T, hT⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hC'
    rw [← hT, PrimeSpectrum.ConstructibleSetData.toSet] at hpC'
    simp only [Set.mem_iUnion, exists_prop] at hpC'
    obtain ⟨B, hBT, hpB⟩ := hpC'
    let ev : Polynomial (MvPolynomial (Fin n) M) →+* Polynomial M :=
      Polynomial.mapRingHom (MvPolynomial.eval a)
    have hev_surj : Function.Surjective ev :=
      Polynomial.map_surjective _ (fun r => ⟨MvPolynomial.C r, by simp⟩)
    have hker_le : RingHom.ker ev ≤ p.asIdeal := by
      intro P hP
      have hcoeff : ∀ k : ℕ, P.coeff k ∈ (evalPt a).asIdeal := by
        intro k
        have := congrArg (fun Q => Q.coeff k) hP
        simpa [ev, mem_evalPt_iff] using this
      rw [← hpa] at hcoeff
      rw [Polynomial.as_sum_support_C_mul_X_pow P]
      refine p.asIdeal.sum_mem fun k _ => p.asIdeal.mul_mem_right _ (hcoeff k)
    let q : Ideal (Polynomial M) := p.asIdeal.map ev
    have hq_comap : q.comap ev = p.asIdeal := by
      rw [Ideal.comap_map_of_surjective ev hev_surj]
      exact sup_eq_left.mpr hker_le
    have hq_prime : q.IsPrime :=
      Ideal.map_isPrime_of_surjective hev_surj hker_le
    have hBg : ∀ i : Fin B.n, ev (B.g i) ∈ q := fun i =>
      Ideal.mem_map_of_mem ev (hpB.1 (Set.mem_range_self i))
    have hBf : ev B.f ∉ q := by
      intro hmemf
      have : B.f ∈ p.asIdeal := by rw [← hq_comap]; exact hmemf
      exact hpB.2 (by simpa [PrimeSpectrum.mem_zeroLocus] using this)
    have exists_c : ∃ c : M, (∀ i : Fin B.n, Polynomial.eval c (ev (B.g i)) = 0) ∧
        Polynomial.eval c (ev B.f) ≠ 0 := by
      by_cases hbot : q = ⊥
      · rw [hbot] at hBg hBf
        have hfne : ev B.f ≠ 0 := fun h => hBf (by simp [h])
        have hinf : (Set.univ : Set M).Infinite := Set.infinite_univ
        have hfin : {c : M | (ev B.f).eval c = 0}.Finite :=
          (Polynomial.roots (ev B.f)).finite_toSet.subset fun c hc => by
            simpa [Polynomial.mem_roots hfne] using hc
        obtain ⟨c, _, hcne⟩ := (hinf.sdiff hfin).nonempty
        refine ⟨c, fun i => ?_, hcne⟩
        have hzero : ev (B.g i) = 0 := by simpa using hBg i
        simp [hzero]
      · have hmax : q.IsMaximal := hq_prime.isMaximal hbot
        obtain ⟨h, hq_eq⟩ := Submodule.IsPrincipal.principal q
        have hh_ne : h ≠ 0 := by
          intro h0
          apply hbot
          rw [hq_eq, h0]
          simp
        have hh_not_unit : ¬ IsUnit h := fun hu => hq_prime.ne_top (by
          rw [hq_eq, Ideal.span_singleton_eq_top]; exact hu)
        have hdeg : 0 < h.natDegree :=
          Polynomial.natDegree_pos_iff_degree_pos.mpr
            (Polynomial.degree_pos_of_ne_zero_of_nonunit hh_ne hh_not_unit)
        obtain ⟨c, hc⟩ := IsAlgClosed.exists_root h (by
          intro hd
          have h0 : h.natDegree = 0 := Polynomial.natDegree_eq_of_degree_eq_some hd
          omega)
        have hX_sub_dvd : Polynomial.X - Polynomial.C c ∣ h :=
          Polynomial.dvd_iff_isRoot.mpr hc
        have hq_eq_X : q = Ideal.span {Polynomial.X - Polynomial.C c} := by
          apply hmax.eq_of_le
          · intro htop
            have := Ideal.span_singleton_eq_top.mp htop
            have := Polynomial.natDegree_eq_zero_of_isUnit this
            simp at this
          · rw [hq_eq, Ideal.span_singleton_le_span_singleton]
            exact hX_sub_dvd
        refine ⟨c, fun i => ?_, ?_⟩
        · have hi := hBg i
          rw [hq_eq_X, Ideal.mem_span_singleton] at hi
          exact Polynomial.dvd_iff_isRoot.mp hi
        · intro hroot
          apply hBf
          rw [hq_eq_X, Ideal.mem_span_singleton]
          exact Polynomial.dvd_iff_isRoot.mpr hroot
    obtain ⟨c, hc_g, hc_f⟩ := exists_c
    refine ⟨c, (hmem (Fin.cons c a)).mpr ?_⟩
    have hp_in_C' : PrimeSpectrum.comap e.symm.toRingHom (evalPt (Fin.cons c a)) ∈ C' := by
      rw [← hT, PrimeSpectrum.ConstructibleSetData.toSet]
      simp only [Set.mem_iUnion, exists_prop]
      refine ⟨B, hBT, ?_, ?_⟩
      · intro P hP
        obtain ⟨i, rfl⟩ := hP
        change MvPolynomial.eval (Fin.cons c a) (e.symm (B.g i)) = 0
        rw [← hsnoc_eval a c (B.g i)]
        exact hc_g i
      · intro hzero
        have : MvPolynomial.eval (Fin.cons c a) (e.symm B.f) = 0 := by
          simpa [PrimeSpectrum.mem_zeroLocus, mem_evalPt_iff] using hzero
        rw [← hsnoc_eval a c B.f] at this
        exact hc_f this
    change PrimeSpectrum.comap e.toRingHom (PrimeSpectrum.comap e.symm.toRingHom (evalPt (Fin.cons c a))) ∈ C at hp_in_C'
    have heq : PrimeSpectrum.comap e.toRingHom (PrimeSpectrum.comap e.symm.toRingHom (evalPt (Fin.cons c a))) =
        evalPt (Fin.cons c a) := by
      ext x
      exact show e.symm (e x) ∈ (evalPt (Fin.cons c a)).asIdeal ↔ x ∈ (evalPt (Fin.cons c a)).asIdeal by simp
    rw [heq] at hp_in_C'
    exact hp_in_C'

private lemma term_to_mvPoly {M : Type*} [Field M]
    [FirstOrder.Ring.CompatibleRing M] {n : ℕ}
    (t : Language.ring.Term (Fin n)) :
    ∃ P : MvPolynomial (Fin n) M, ∀ a : Fin n → M,
      Term.realize a t = MvPolynomial.eval a P := by
  induction t with
  | var v => exact ⟨MvPolynomial.X v, fun a => by simp⟩
  | func f ts ih =>
    cases f with
    | add =>
      obtain ⟨P₁, h1⟩ := ih 0
      obtain ⟨P₂, h2⟩ := ih 1
      refine ⟨P₁ + P₂, fun a => ?_⟩
      change Structure.funMap FirstOrder.Ring.addFunc (fun i => Term.realize a (ts i)) = _
      rw [FirstOrder.Ring.CompatibleRing.funMap_add, h1 a, h2 a, map_add]
    | mul =>
      obtain ⟨P₁, h1⟩ := ih 0
      obtain ⟨P₂, h2⟩ := ih 1
      refine ⟨P₁ * P₂, fun a => ?_⟩
      change Structure.funMap FirstOrder.Ring.mulFunc (fun i => Term.realize a (ts i)) = _
      rw [FirstOrder.Ring.CompatibleRing.funMap_mul, h1 a, h2 a, map_mul]
    | neg =>
      obtain ⟨P₁, h1⟩ := ih 0
      refine ⟨-P₁, fun a => ?_⟩
      change Structure.funMap FirstOrder.Ring.negFunc (fun i => Term.realize a (ts i)) = _
      rw [FirstOrder.Ring.CompatibleRing.funMap_neg, h1 a, map_neg]
    | zero =>
      exact ⟨0, fun a => by
        change Structure.funMap (FirstOrder.Ring.zeroFunc : Language.ring.Constants) _ = 0
        exact FirstOrder.Ring.CompatibleRing.funMap_zero _⟩
    | one =>
      exact ⟨1, fun a => by
        rw [map_one]
        change Structure.funMap (FirstOrder.Ring.oneFunc : Language.ring.Constants) _ = (1 : M)
        exact FirstOrder.Ring.CompatibleRing.funMap_one _⟩

private lemma isZariskiConstr_comp_equiv {M : Type*} [Field M] {n m : ℕ}
    (σ : Fin n ≃ Fin m) {S : Set (Fin n → M)} (hS : IsZariskiConstr S) :
    IsZariskiConstr {a : Fin m → M | a ∘ σ ∈ S} := by
  obtain ⟨C, hC, hmem⟩ := hS
  let e : MvPolynomial (Fin n) M ≃ₐ[M] MvPolynomial (Fin m) M := MvPolynomial.renameEquiv M σ
  let he : PrimeSpectrum (MvPolynomial (Fin m) M) ≃ₜ PrimeSpectrum (MvPolynomial (Fin n) M) :=
    { toFun := PrimeSpectrum.comap e.toRingHom
      invFun := PrimeSpectrum.comap e.symm.toRingHom
      left_inv := fun p => by
        ext x
        exact show e (e.symm x) ∈ p.asIdeal ↔ x ∈ p.asIdeal by simp
      right_inv := fun q => by
        ext x
        exact show e.symm (e x) ∈ q.asIdeal ↔ x ∈ q.asIdeal by simp
      continuous_toFun := PrimeSpectrum.continuous_comap _
      continuous_invFun := PrimeSpectrum.continuous_comap _ }
  refine ⟨he.symm '' C, ?_, ?_⟩
  · exact hC.image_of_isClosedEmbedding he.symm.isClosedEmbedding
      (by
        rw [he.symm.surjective.range_eq, Set.compl_univ]
        intro U _ _; simp)
  · intro a
    change a ∘ σ ∈ S ↔ evalPt a ∈ he.symm '' C
    rw [hmem (a ∘ σ)]
    constructor
    · intro ha
      refine ⟨evalPt (a ∘ σ), ha, ?_⟩
      ext f
      change MvPolynomial.eval (a ∘ σ) (e.symm f) = 0 ↔ MvPolynomial.eval a f = 0
      simp only [e, MvPolynomial.renameEquiv_symm, MvPolynomial.renameEquiv_apply,
        MvPolynomial.eval_rename]
      have : (a ∘ ⇑σ) ∘ ⇑σ.symm = a := by funext i; simp
      rw [this]
    · rintro ⟨q, hq, hqa⟩
      have heq : q = evalPt (a ∘ σ) := by
        ext f
        have h1 := congrArg (fun p : PrimeSpectrum (MvPolynomial (Fin m) M) => e f ∈ p.asIdeal) hqa
        have h2 : (e f ∈ (he.symm q).asIdeal) ↔ (f ∈ q.asIdeal) := by
          change e.symm (e f) ∈ q.asIdeal ↔ f ∈ q.asIdeal
          simp
        have h3 : (e f ∈ (evalPt a).asIdeal) ↔ (MvPolynomial.eval (a ∘ σ) f = 0) := by
          change MvPolynomial.eval a (e f) = 0 ↔ _
          simp [e, MvPolynomial.eval_rename]
        simpa [h2, h3, mem_evalPt_iff] using h1
      rw [← heq]
      exact hq

private lemma isZariskiConstr_exists_snoc {M : Type*} [Field M] [IsAlgClosed M] {n : ℕ}
    {S : Set (Fin (n + 1) → M)} (hS : IsZariskiConstr S) :
    IsZariskiConstr {a : Fin n → M | ∃ c : M, Fin.snoc a c ∈ S} := by
  let σ : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap 0 (Fin.last n)
  let σ' : Fin (n + 1) ≃ Fin (n + 1) :=
    { toFun := Fin.cases (Fin.last n) Fin.castSucc
      invFun := Fin.lastCases 0 Fin.succ
      left_inv := fun i => by cases i using Fin.cases <;> simp
      right_inv := fun i => by cases i using Fin.lastCases <;> simp }
  have hS' : IsZariskiConstr {b : Fin (n + 1) → M | b ∘ σ'.symm ∈ S} :=
    isZariskiConstr_comp_equiv σ'.symm hS
  have hex := isZariskiConstr_exists hS'
  convert hex using 1
  ext a
  apply exists_congr
  intro c
  have : Fin.cons c a ∘ σ'.symm = Fin.snoc a c := by
    funext i
    cases i using Fin.lastCases <;> simp [σ']
  simp [this]

private lemma isZariskiConstr_boundedFormula {M : Type*} [Field M] [IsAlgClosed M]
    [FirstOrder.Ring.CompatibleRing M] :
    ∀ {n l : ℕ} (φ : Language.ring.BoundedFormula (Fin n) l),
      IsZariskiConstr {a : Fin (n + l) → M |
        φ.Realize (fun i => a (Fin.castAdd l i)) (fun j => a (Fin.natAdd n j))} := by
  intro n l φ
  induction φ with
  | falsum =>
    convert isZariskiConstr_false (M := M) (n := _ + _) using 1
    ext a
    simp [BoundedFormula.Realize]
  | @equal l' t₁ t₂ =>
    let e : (Fin n ⊕ Fin l') ≃ Fin (n + l') := finSumFinEquiv
    obtain ⟨P₁, h1⟩ := term_to_mvPoly (M := M) (t₁.relabel e)
    obtain ⟨P₂, h2⟩ := term_to_mvPoly (M := M) (t₂.relabel e)
    have hZ := isZariskiConstr_zero (M := M) (P₁ - P₂)
    convert hZ using 1
    ext a
    simp only [Set.mem_ofPred_eq, map_sub, sub_eq_zero]
    have hrel : ∀ (t : Language.ring.Term (Fin n ⊕ Fin l')),
        Term.realize (Sum.elim (fun i => a (Fin.castAdd l' i)) (fun j => a (Fin.natAdd n j))) t =
          Term.realize a (t.relabel e) := by
      intro t
      rw [Term.realize_relabel]
      congr 1
      funext x
      cases x <;> simp [e]
    change Term.realize (Sum.elim (fun i => a (Fin.castAdd l' i)) (fun j => a (Fin.natAdd n j))) t₁ =
      Term.realize (Sum.elim (fun i => a (Fin.castAdd l' i)) (fun j => a (Fin.natAdd n j))) t₂ ↔ _
    rw [hrel t₁, hrel t₂, h1 a, h2 a]
  | rel r _ => exact Empty.elim r
  | imp φ₁ φ₂ ih₁ ih₂ =>
    have h := isZariskiConstr_union (isZariskiConstr_compl ih₁) ih₂
    convert h using 1
    ext a
    simp [imp_iff_not_or]
  | @all l' ψ ih =>
    have h := isZariskiConstr_compl (isZariskiConstr_exists_snoc (isZariskiConstr_compl ih))
    convert h using 1
    ext a
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, BoundedFormula.realize_all]
    have hargs : ∀ x : M,
        (fun i : Fin n => Fin.snoc (α := fun _ => M) a x (Fin.castAdd (l' + 1) i)) =
          (fun i => a (Fin.castAdd l' i)) ∧
        (fun j : Fin (l' + 1) => Fin.snoc (α := fun _ => M) a x (Fin.natAdd n j)) =
          Fin.snoc (α := fun _ => M) (fun j => a (Fin.natAdd n j)) x := by
      intro x
      constructor
      · funext i
        have hcast : Fin.castAdd (l' + 1) i = (Fin.castAdd l' i).castSucc := by ext; simp
        rw [hcast, Fin.snoc_castSucc]
      · funext j
        refine Fin.lastCases ?_ ?_ j
        · have hlast : Fin.natAdd n (Fin.last l') = Fin.last (n + l') := by ext; simp
          rw [hlast, Fin.snoc_last, Fin.snoc_last]
        · intro j'
          have hcs : Fin.natAdd n j'.castSucc = (Fin.natAdd n j').castSucc := by ext; simp
          rw [hcs, Fin.snoc_castSucc, Fin.snoc_castSucc]
    constructor
    · intro hall ⟨x, hx⟩
      apply hx
      obtain ⟨h1, h2⟩ := hargs x
      change ψ.Realize (fun i : Fin n => Fin.snoc (α := fun _ => M) a x (Fin.castAdd (l' + 1) i))
        (fun j : Fin (l' + 1) => Fin.snoc (α := fun _ => M) a x (Fin.natAdd n j))
      rw [h1, h2]
      exact hall x
    · intro hnex x
      by_contra hnotx
      apply hnex
      refine ⟨x, ?_⟩
      obtain ⟨h1, h2⟩ := hargs x
      change ¬ ψ.Realize (fun i : Fin n => Fin.snoc (α := fun _ => M) a x (Fin.castAdd (l' + 1) i))
        (fun j : Fin (l' + 1) => Fin.snoc (α := fun _ => M) a x (Fin.natAdd n j))
      rw [h1, h2]
      exact hnotx

private lemma noOrder_ringFormula_of_isAlgClosed {M : Type*} [Field M] [IsAlgClosed M]
    [FirstOrder.Ring.CompatibleRing M]
    {m k : ℕ} (φ : Language.ring.Formula (Fin m ⊕ Fin k)) :
    NoOrder (fun (x : Fin m → M) (y : Fin k → M) => φ.Realize (Sum.elim x y)) := by
  let e : (Fin m ⊕ Fin k) ≃ Fin (m + k) := finSumFinEquiv
  let φ' : Language.ring.Formula (Fin (m + k)) := φ.relabel e
  have hC := isZariskiConstr_boundedFormula (M := M) φ'
  obtain ⟨C, hCc, hmem⟩ := hC
  obtain ⟨T, hT⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hCc
  let reidx : MvPolynomial (Fin (m + k)) M →+* MvPolynomial (Fin m ⊕ Fin k) M :=
    (MvPolynomial.rename e.symm).toRingHom
  let T' : PrimeSpectrum.ConstructibleSetData (MvPolynomial (Fin m ⊕ Fin k) M) :=
    T.map reidx
  have hno := noOrder_of_constructibleSetData T'
  convert hno using 1
  ext x y
  let a : Fin (m + k) → M := Sum.elim x y ∘ e.symm
  have hreal : φ.Realize (Sum.elim x y) ↔ φ'.Realize a := by
    simp only [φ', Formula.relabel, Formula.Realize, BoundedFormula.realize_relabel, a]
    have heq1 : (Sum.elim x y ∘ ⇑e.symm) ∘ ⇑e = Sum.elim x y := by
      funext v; simp
    change BoundedFormula.Realize φ (Sum.elim x y) default ↔
      BoundedFormula.Realize φ ((Sum.elim x y ∘ ⇑e.symm) ∘ ⇑e) default
    rw [heq1]
  rw [hreal]
  have hmem_a := hmem a
  have hpt : evalPt a ∈ C ↔
      ∃ B ∈ T', (∀ i : Fin B.n, MvPolynomial.eval (Sum.elim x y) (B.g i) = 0) ∧
        MvPolynomial.eval (Sum.elim x y) B.f ≠ 0 := by
    rw [← hT, PrimeSpectrum.ConstructibleSetData.toSet]
    simp only [T', PrimeSpectrum.ConstructibleSetData.map, Finset.mem_image,
      Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨B, hBT, hB⟩
      refine ⟨B.map reidx, ⟨B, hBT, rfl⟩, ?_, ?_⟩
      · intro i
        have hi := hB.1 (Set.mem_range_self i)
        change MvPolynomial.eval (Sum.elim x y) (MvPolynomial.rename e.symm (B.g i)) = 0
        rw [MvPolynomial.eval_rename]
        simpa [a, PrimeSpectrum.mem_zeroLocus, mem_evalPt_iff] using hi
      · intro hf
        change MvPolynomial.eval (Sum.elim x y) (MvPolynomial.rename e.symm B.f) = 0 at hf
        rw [MvPolynomial.eval_rename] at hf
        exact hB.2 (by simpa [a, PrimeSpectrum.mem_zeroLocus, mem_evalPt_iff] using hf)
    · rintro ⟨_, ⟨B, hBT, rfl⟩, hg, hf⟩
      refine ⟨B, hBT, ?_, ?_⟩
      · rintro _ ⟨i, rfl⟩
        have hi := hg i
        change MvPolynomial.eval (Sum.elim x y) (MvPolynomial.rename e.symm (B.g i)) = 0 at hi
        rw [MvPolynomial.eval_rename] at hi
        simpa [a, PrimeSpectrum.mem_zeroLocus, mem_evalPt_iff] using hi
      · intro hzero
        apply hf
        change MvPolynomial.eval (Sum.elim x y) (MvPolynomial.rename e.symm B.f) = 0
        rw [MvPolynomial.eval_rename]
        simpa [a, PrimeSpectrum.mem_zeroLocus, mem_evalPt_iff] using hzero
  have heq_real : φ'.Realize a ↔ evalPt a ∈ C := by
    convert hmem_a using 1
    simp only [Set.mem_ofPred_eq, Formula.Realize]
    have h1 : (fun i : Fin (m + k) => a (Fin.castAdd 0 i)) = a := by
      funext i; congr 1
    have h2 : (fun j : Fin 0 => a (Fin.natAdd (m + k) j)) = default := by
      funext j; exact Fin.elim0 j
    rw [h1, h2]
  exact heq_real.trans hpt

end ConstructibleDefinability

/-- Every algebraically closed field is model-theoretically stable in `Language.ring`
([Ma02, Example 4.1.14]; see [Wikipedia: Stable theory](https://en.wikipedia.org/wiki/Stable_theory)). -/
theorem isStableRing_of_isAlgClosed (K : Type*) [Field K] [IsAlgClosed K] :
    FirstOrder.Ring.IsStableRing K := by
  classical
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  intro m k φ
  by_contra hnot
  have hnot' : ∀ n : ℕ, ∃ (a : Fin n → Fin m → K) (b : Fin n → Fin k → K),
      ∀ i j : Fin n, φ.Realize (Sum.elim (a i) (b j)) ↔ i ≤ j := by
    intro n
    exact not_not.mp fun h => hnot ⟨n, h⟩
  let C := (ℕ × Fin m) ⊕ (ℕ × Fin k)
  let L' := Language.ring.withConstants C
  let constA : ℕ → Fin m → L'.Term Empty := fun i r =>
    Term.func (l := 0) (Sum.inr (Sum.inl (i, r) : (Language.constantsOn C).Functions 0)) Fin.elim0
  let constB : ℕ → Fin k → L'.Term Empty := fun j s =>
    Term.func (l := 0) (Sum.inr (Sum.inr (j, s) : (Language.constantsOn C).Functions 0)) Fin.elim0
  let φ' : L'.Formula (Fin m ⊕ Fin k) := (Language.lhomWithConstants Language.ring C).onFormula φ
  let pairSent : ℕ → ℕ → L'.Sentence := fun i j =>
    BoundedFormula.subst φ' (Sum.elim (constA i) (constB j))
  let baseTheory : L'.Theory :=
    (Language.lhomWithConstants Language.ring C).onTheory (Theory.ACF (ringChar K))
  let orderAxioms : L'.Theory :=
    {s | ∃ i j : ℕ, (i ≤ j ∧ s = pairSent i j) ∨ (j < i ∧ s = (pairSent i j).not)}
  let T : L'.Theory := baseTheory ∪ orderAxioms
  have hfin : T.IsFinitelySatisfiable := by
    intro T0 hT0
    have hbd : ∃ N : ℕ, ∀ s ∈ T0, s ∈ orderAxioms →
        ∃ i j : ℕ, i < N ∧ j < N ∧
          ((i ≤ j ∧ s = pairSent i j) ∨ (j < i ∧ s = (pairSent i j).not)) := by
      induction T0 using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | @insert s T0 _ ih =>
        obtain ⟨N, hN⟩ := ih (fun t ht => hT0 (Finset.mem_insert_of_mem ht))
        by_cases hs : s ∈ orderAxioms
        · obtain ⟨i, j, hij⟩ := hs
          refine ⟨max N (max (i + 1) (j + 1)), fun t ht hto => ?_⟩
          rcases Finset.mem_insert.mp ht with rfl | ht0
          · exact ⟨i, j, by omega, by omega, hij⟩
          · obtain ⟨i', j', hi', hj', h⟩ := hN t ht0 hto
            exact ⟨i', j', by omega, by omega, h⟩
        · refine ⟨N, fun t ht hto => ?_⟩
          rcases Finset.mem_insert.mp ht with rfl | ht0
          · exact absurd hto hs
          · exact hN t ht0 hto
    obtain ⟨N, hN⟩ := hbd
    obtain ⟨a, b, hab⟩ := hnot' N
    let _ : (Language.constantsOn C).Structure K :=
      Language.constantsOn.structure fun c =>
        match c with
        | Sum.inl (i, r) => if hi : i < N then a ⟨i, hi⟩ r else 0
        | Sum.inr (j, s) => if hj : j < N then b ⟨j, hj⟩ s else 0
    have hK_ACF : (Theory.ACF (ringChar K)).Model K := by
      let _ : CharP K (ringChar K) := ringChar.charP K
      exact inferInstance
    have hK_pair : ∀ (i j : ℕ) (hi : i < N) (hj : j < N),
        Sentence.Realize K (pairSent i j) ↔ i ≤ j := by
      intro i j hi hj
      change BoundedFormula.Realize
        (BoundedFormula.subst φ' (Sum.elim (constA i) (constB j)))
        default default ↔ i ≤ j
      rw [BoundedFormula.realize_subst]
      have hsub : (fun x : Fin m ⊕ Fin k =>
          Term.realize (default : Empty → K) (Sum.elim (constA i) (constB j) x)) =
          Sum.elim (a ⟨i, hi⟩) (b ⟨j, hj⟩) := by
        funext x
        cases x with
        | inl r =>
          change (if hi' : i < N then a ⟨i, hi'⟩ r else 0) = a ⟨i, hi⟩ r
          simp [hi]
        | inr s =>
          change (if hj' : j < N then b ⟨j, hj'⟩ s else 0) = b ⟨j, hj⟩ s
          simp [hj]
      change φ'.Realize (fun x => Term.realize (default : Empty → K) (Sum.elim (constA i) (constB j) x)) ↔ i ≤ j
      rw [hsub, show φ' = (Language.lhomWithConstants Language.ring C).onFormula φ from rfl,
        LHom.realize_onFormula]
      simpa [Fin.le_iff_val_le_val] using hab ⟨i, hi⟩ ⟨j, hj⟩
    have : K ⊨ (T0 : L'.Theory) := by
      rw [Theory.model_iff]
      intro s hs
      rcases hT0 hs with hb | ho
      · obtain ⟨s0, hs0, rfl⟩ := hb
        exact ((Language.lhomWithConstants Language.ring C).realize_onSentence K s0).mpr
          (hK_ACF.realize_of_mem s0 hs0)
      · obtain ⟨i, j, hi, hj, h⟩ := hN s hs ho
        rcases h with ⟨hij, rfl⟩ | ⟨hji, rfl⟩
        · exact (hK_pair i j hi hj).mpr hij
        · rw [Sentence.realize_not, hK_pair i j hi hj]
          omega
    exact Theory.Model.isSatisfiable K
  obtain ⟨M⟩ := Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr hfin
  let _ : Language.ring.Structure M :=
    (Language.lhomWithConstants Language.ring C).reduct M
  have hM_ACF : (Theory.ACF (ringChar K)).Model M := by
    rw [Theory.model_iff]
    intro s hs
    have hmem : ((Language.lhomWithConstants Language.ring C).onSentence s) ∈ T :=
      Or.inl ⟨s, hs, rfl⟩
    exact ((Language.lhomWithConstants Language.ring C).realize_onSentence M s).mp
      (Theory.realize_sentence_of_mem T hmem)
  let _ : Field M := FirstOrder.Field.fieldOfModelACF (ringChar K) M
  have : Theory.field.Model M := FirstOrder.Field.modelField_of_modelACF (ringChar K) M
  let _ := FirstOrder.Field.compatibleRingOfModelField M
  have : IsAlgClosed M := FirstOrder.Field.isAlgClosed_of_model_ACF (ringChar K) M
  let aM : ℕ → Fin m → M := fun i r => Term.realize default (constA i r)
  let bM : ℕ → Fin k → M := fun j s => Term.realize default (constB j s)
  have hM_pair : ∀ i j : ℕ, φ.Realize (Sum.elim (aM i) (bM j)) ↔ i ≤ j := by
    intro i j
    have hsat : ∀ s ∈ orderAxioms, Sentence.Realize M s :=
      fun s hs => Theory.realize_sentence_of_mem T (Or.inr hs)
    have hiff : Sentence.Realize M (pairSent i j) ↔ φ.Realize (Sum.elim (aM i) (bM j)) := by
      change BoundedFormula.Realize
        (BoundedFormula.subst φ' (Sum.elim (constA i) (constB j)))
        default default ↔ _
      rw [BoundedFormula.realize_subst]
      have hsub : (fun x : Fin m ⊕ Fin k =>
          Term.realize (default : Empty → M) (Sum.elim (constA i) (constB j) x)) =
          Sum.elim (aM i) (bM j) := by
        funext x; cases x <;> rfl
      change φ'.Realize (fun x => Term.realize (default : Empty → M) (Sum.elim (constA i) (constB j) x)) ↔ _
      rw [hsub, show φ' = (Language.lhomWithConstants Language.ring C).onFormula φ from rfl,
        LHom.realize_onFormula]
    rw [← hiff]
    constructor
    · intro hp
      by_contra hnotle
      have hlt : j < i := lt_of_not_ge hnotle
      have hn := hsat (pairSent i j).not ⟨i, j, Or.inr ⟨hlt, rfl⟩⟩
      exact (Sentence.realize_not M).mp hn hp
    · intro hle
      exact hsat (pairSent i j) ⟨i, j, Or.inl ⟨hle, rfl⟩⟩
  have hno := noOrder_ringFormula_of_isAlgClosed (M := M) φ
  exact hno.1 ⟨fun i => aM (i + 1), fun j => bM j, fun i j => by
    dsimp only
    rw [hM_pair]; constructor <;> intro h <;> omega⟩

end StableFieldConjecture
