/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import BeliefRevision

/-! All rankings of three worlds give a contraction with all eight postulates: add to the possible
worlds the most plausible ones in which `φ` is false. -/

namespace BeliefRevisionTest.Exhaustive

open BeliefRevision BeliefRevision.Tagged

/-- The most plausible worlds of a set. -/
def bestOf (rank : Fin 3 → Fin 3) (A : Finset (Fin 3)) : Finset (Fin 3) :=
  A.filter fun a => ∀ b ∈ A, rank a ≤ rank b

/-- All 27 rankings give a contraction function. -/
example : ∀ rank i, ContractionCheck () (fun _ _ => ()) (bestOf rank .univ)
    (fun φ : Finset (Fin 3) × Unit => bestOf rank .univ ∪ bestOf rank φ.1ᶜ) i := by decide +kernel

end BeliefRevisionTest.Exhaustive
