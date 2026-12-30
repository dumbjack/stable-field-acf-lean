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

/-- Every algebraically closed field is model-theoretically stable in `Language.ring`
([Ma02, Example 4.1.14]; see [Wikipedia: Stable theory](https://en.wikipedia.org/wiki/Stable_theory)). -/
theorem isStableRing_of_isAlgClosed (K : Type*) [Field K] [IsAlgClosed K] :
    FirstOrder.Ring.IsStableRing K := by
  sorry

end StableFieldConjecture
