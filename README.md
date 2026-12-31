# belief-revision

[![CI](https://github.com/moenarch-research/belief-revision/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/belief-revision/actions/workflows/ci.yml)

Belief change after Alchourrón, Gärdenfors and Makinson (AGM), in Lean 4 on top of Mathlib.

**[Tour with examples](https://moenarch-research.github.io/belief-revision/)** · [all definitions and theorems](https://moenarch-research.github.io/belief-revision/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`BeliefRevision.Logic`](BeliefRevision/Logic.lean) | the underlying logic: a closure operator with the deduction theorem and classical negation; theories, worlds, Lindenbaum’s lemma; classical propositional logic and its compactness |
| [`BeliefRevision.Postulates`](BeliefRevision/Postulates.lean) | the AGM postulates for contraction and revision; the Levi and Harper identities as inverse bijections; Gärdenfors’s theorem on the Ramsey test |
| [`BeliefRevision.PartialMeet`](BeliefRevision/PartialMeet.lean) | partial meet contraction, with the representation theorems for the six basic postulates and for all eight |
| [`BeliefRevision.Grove`](BeliefRevision/Grove.lean) | revision by the most plausible worlds: the theorem of Grove, with total preorders and with spheres, and that of Katsuno and Mendelzon |
| [`BeliefRevision.Iterated`](BeliefRevision/Iterated.lean) | iterated revision: the postulates of Darwiche and Pearl, their conditions on orders, lexicographic and natural revision |
| [`BeliefRevision.Independence`](BeliefRevision/Independence.lean) | no contraction postulate follows from the other seven |
| [`BeliefRevision.IndependenceRevision`](BeliefRevision/IndependenceRevision.lean) | no revision postulate follows from the other seven |

For example:

```lean
theorem isContraction_iff_partialMeet (hL : L.Compact) (hK : L.IsTheory K) {c : F → Set F} :
    IsContraction L K c ↔ ∃ γ R, IsSelection L K γ ∧ (∀ X Y Z, R X Y → R Y Z → R X Z) ∧
      IsRelational L K R γ ∧ c = partialMeet L K γ

theorem grove (hL : L.Compact) (hK : L.IsTheory K) :
    IsRevision L K r ↔ ∃ le : L.World → L.World → Prop,
      IsTotalPreorder le ∧ Faithful (L.worldsOfSet K) le ∧
      (∀ φ, (L.worldsOf φ).Nonempty → (minimals le (L.worldsOf φ)).Nonempty) ∧
      ∀ φ, r φ = L.theoryOf (minimals le (L.worldsOf φ))
```

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "BeliefRevision"
git = "https://github.com/moenarch-research/belief-revision"
rev = "v0.1.0"
```

Then `import BeliefRevision`, or a single module. Version 0.1.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

A contraction or revision function is taken for one fixed belief set, as in the AGM paper. How the functions for different belief sets hang together is only treated in `Iterated`, and there for propositions as sets of worlds.

The logic is abstract: any closure operator with `⊥`, `→`, the deduction theorem and double negation elimination. Compactness is assumed where it is used. The primitive connectives are `⊥` and `→`, and the others are defined.

The theorem of Katsuno and Mendelzon is for finitely many atoms. The representation theorem for iterated revision, and the conditions for (C3) and (C4), are for finitely many worlds.

Not covered: Grove’s second model, which orders formulas, epistemic entrenchment, safe and kernel contraction, belief bases, belief update, multiple contraction, and ranking functions.

## Related work

* [reviser](https://github.com/namin/reviser) is a program that accepts a revision operator only together with proofs of AGM postulates. A belief set there is a finite list of literals, and consistency takes the place of logical closure. It has the Levi and Harper identities for its own operators, and one operator that violates the second postulate of Darwiche and Pearl. Here a belief set is a theory of an arbitrary logic, and the theorems are about all operators.
* [belief-revision-dp-nonprioritized](https://github.com/jrobert1430-cyber/belief-revision-dp-nonprioritized) is about revision that may refuse new information. It shows that the first two postulates of Darwiche and Pearl then cannot hold without restriction, and it has a contraction of belief bases without recovery. This library treats neither subject.

A search on GitHub for partial meet contraction and for Grove’s spheres in Lean found nothing else.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

The tests enumerate, for three worlds, all functions that select a nonempty part of every nonempty set, and count those that satisfy the eight revision postulates. The number is that of the faithful total preorders, as Grove’s theorem predicts: 13 for the inconsistent belief set and 3 for a belief set with one world.

## References

* C. E. Alchourrón, P. Gärdenfors and D. Makinson, *On the logic of theory change: partial meet contraction and revision functions*, Journal of Symbolic Logic 50 (1985)
* P. Gärdenfors, *Belief revisions and the Ramsey test for conditionals*, The Philosophical Review 95 (1986)
* P. Gärdenfors, *Knowledge in Flux*, MIT Press (1988)
* A. Grove, *Two modellings for theory change*, Journal of Philosophical Logic 17 (1988)
* H. Katsuno and A. O. Mendelzon, *Propositional knowledge base revision and minimal change*, Artificial Intelligence 52 (1991)
* A. C. Nayak, *Iterated belief change based on epistemic entrenchment*, Erkenntnis 41 (1994)
* M. Freund and D. Lehmann, *Belief revision and rational inference*, Technical Report TR-94-16, Leibniz Center for Research in Computer Science, Hebrew University (1994)
* C. Boutilier, *Iterated revision and minimal change of conditional beliefs*, Journal of Philosophical Logic 25 (1996)
* A. Darwiche and J. Pearl, *On the logic of iterated belief revision*, Artificial Intelligence 89 (1997)
* S. O. Hansson, *Logic of Belief Revision*, Stanford Encyclopedia of Philosophy

## Origin

Written for moenarch-research.

## Licence

[Apache 2.0](LICENSE)
