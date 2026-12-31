/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import BeliefRevision

/-! Exhaustive checks on three worlds, by computation: with `decide` in the kernel for the rankings,
and with the evaluator, `#guard`, for the enumeration.

Every ranking of the worlds gives a revision with all postulates. `ExhaustiveContraction.lean` has
the same for contraction. In the other
direction, all candidate functions are enumerated, and the number of those with all eight postulates
is the number of total preorders that are faithful to the belief set. This is what Grove's theorem
predicts. -/

namespace BeliefRevisionTest.Exhaustive

open BeliefRevision BeliefRevision.Tagged

/-- Formulas are sets of three worlds. -/
abbrev Prop3 : Type := Finset (Fin 3) × Unit

/-- The most plausible worlds of a set. -/
def best (rank : Fin 3 → Fin 3) (A : Finset (Fin 3)) : Finset (Fin 3) :=
  A.filter fun a => ∀ b ∈ A, rank a ≤ rank b

/-- All 27 rankings give a revision function for the most plausible worlds. -/
example : ∀ rank i, RevisionCheck () (fun _ _ => ()) (best rank .univ)
    (fun φ : Prop3 => best rank φ.1) i := by decide +kernel

/-- They also give one for the inconsistent belief set. -/
example : ∀ rank i, RevisionCheck () (fun _ _ => ()) ∅
    (fun φ : Prop3 => best rank φ.1) i := by decide +kernel

/-- A way to choose from a set of two worlds. -/
def pick (n : Fin 3) (a b : Fin 3) : Finset (Fin 3) := ![{a}, {b}, {a, b}] n

/-- A way to choose from the set of three worlds. -/
def pick₃ (n : Fin 7) : Finset (Fin 3) := ![{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, .univ] n

/-- All functions that select a nonempty part of every nonempty set. -/
def candidate (n : Fin 3 × Fin 3 × Fin 3 × Fin 7) (φ : Prop3) : Finset (Fin 3) :=
  if φ.1 = {0, 1} then pick n.1 0 1 else if φ.1 = {0, 2} then pick n.2.1 0 2 else
    if φ.1 = {1, 2} then pick n.2.2.1 1 2 else if φ.1 = .univ then pick₃ n.2.2.2 else φ.1

/-- The number of revision functions for the belief set given by `k`. -/
def count (k : Finset (Fin 3)) : ℕ :=
  (Finset.univ.filter fun n => ∀ i, RevisionCheck () (fun _ _ => ()) k (candidate n) i).card

-- There are 13 total preorders on three worlds.
#guard count ∅ = 13

-- There are 3 total preorders on two worlds: only the worlds outside the belief set matter.
#guard count {0} = 3
#guard count {1} = 3
#guard count {2} = 3

#guard count {0, 1} = 1
#guard count {0, 2} = 1
#guard count {1, 2} = 1
#guard count .univ = 1

/-- The number of contraction functions for the belief set given by `k`, among those that add to the
possible worlds some worlds in which `φ` is false. -/
def countContraction (k : Finset (Fin 3)) : ℕ :=
  (Finset.univ.filter fun n => ∀ i, ContractionCheck () (fun _ _ => ()) k
    (fun φ => k ∪ candidate n (φ.1ᶜ, ())) i).card

-- By the Harper identity there are as many contraction functions. For the inconsistent belief set
-- the enumeration covers all functions, too.
#guard countContraction ∅ = 13

end BeliefRevisionTest.Exhaustive
