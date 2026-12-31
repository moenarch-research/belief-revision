/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import BeliefRevision
import Mathlib.Tactic.DeriveFintype

/-!
# The car does not start

You get into your car. You believe that there is petrol in the tank, that the battery is charged,
and that the car will start. You turn the key, and nothing happens.

Now something among your beliefs must go. But what? Logic only says that they cannot all be true.
It does not say whether to give up the petrol or the battery. And you will certainly not give up
everything: you still believe that you are sitting in a car. The theory of **belief revision** asks
how to change beliefs in a reasonable way when something new comes in that contradicts them.
-/

namespace BeliefRevisionTest.Tour

open BeliefRevision BeliefRevision.Logic

/-!
# Go to the most plausible world that is left

There are three possible worlds in our example. You do not only believe that you are in the first
one. You also have an idea of which of the others is more plausible. An empty tank is a common thing
with you, a dead battery is rarer.

```figure
fine (0,0) "fine" "starts" .accent
tank (1.2,0) "tank" "is empty"
battery (2.4,0) "battery" "is dead"
fine -> tank "less plausible"
tank -> battery "less plausible"
caption: What you believe before you turn the key: the car is fine.
```

You learn that the car does not start. That leaves two worlds. Go to the more plausible of them: the
tank is empty. In general, `minimals le A` contains the most plausible worlds among those in
`A`.
-/

inductive Car | fine | tank | battery
  deriving DecidableEq, Fintype

/-- The smaller the number, the more plausible is the world. -/
def rank : Car → ℕ | .fine => 0 | .tank => 1 | .battery => 2

/-- Your state of mind: the worlds that you consider possible, and the order. -/
def before : State Car where
  bel := {.fine}
  le a b := rank a ≤ rank b
  isTotalPreorder := ⟨fun _ _ => le_total _ _, le_trans⟩
  faithful := by unfold Faithful; decide

/-- The information that the car does not start, as the set of worlds in which this is so. -/
abbrev doesNotStart : Set Car := {.tank, .battery}

example : minimals before.le doesNotStart = {.tank} := by
  ext a; revert a; unfold minimals before; decide

/-!
# Eight rules, and one picture behind them

One can also approach the question from the other side and write down what a reasonable change has
to satisfy. That is what Alchourrón, Gärdenfors and Makinson did in 1985. Their rules are the
**AGM postulates**. Here `K` is the set of all sentences that you believe, and `K * φ` is what you
believe after learning `φ`. These are four of the eight:

* You believe the new information: `φ` is in `K * φ`.
* You believe nothing that does not follow from `K` and `φ` together.
* If `φ` does not contradict `K`, you keep all of `K`.
* What you believe afterwards is consistent, unless `φ` contradicts itself.

None of the eight is superfluous. For each one the library has a function that violates it and
satisfies the other seven (`revision_independent`).

The postulates say nothing about worlds or plausibility. Yet Grove found that they describe exactly
the procedure above. If all sentences that you believe are given, the functions with the eight
postulates (`IsRevision`) are those that go to the most plausible worlds in some order. In this
order the most plausible worlds of all have to be those that agree with your beliefs (`Faithful`),
and every sentence that is true somewhere must have most plausible worlds.
-/

example {F : Type} {L : Logic F} {K : Set F} {r : F → Set F} (hL : L.Compact)
    (hK : L.IsTheory K) :
    IsRevision L K r ↔ ∃ le : L.World → L.World → Prop,
      IsTotalPreorder le ∧ Faithful (L.worldsOfSet K) le ∧
      (∀ φ, (L.worldsOf φ).Nonempty → (minimals le (L.worldsOf φ)).Nonempty) ∧
      ∀ φ, r φ = L.theoryOf (minimals le (L.worldsOf φ)) :=
  grove hL hK

/-!
`L` can be any logic that treats “not” and “if … then” in the classical way. It has to be
**compact**: what follows from infinitely many sentences follows from finitely many of them.
`IsTheory` says that `K` contains everything that follows from it.

# To accept something, first make room for it

Sometimes one does not learn that a belief is false, but only loses the reason for it. Then one
wants to give it up without believing the opposite. This is **contraction**, written `K ÷ φ`, and
there are eight postulates for it too (`IsContraction`).

Revision and contraction are two sides of one thing. To accept “the car does not start”, first give
up “the car starts”, then add the new sentence. In the other direction, what remains if you give up
`φ` is what you believe now and would still believe if you learned that `φ` is false. The library
proves that these two translations are inverse to each other. So contractions and revisions
correspond one to one.
-/

example {F : Type} {L : Logic F} {K : Set F} (hK : L.IsTheory K) :
    {c // IsContraction L K c} ≃ {r // IsRevision L K r} :=
  contractionEquivRevision hK

/-!
# The belief that comes back

One of the postulates for contraction is disputed. It is called **recovery**: if you give up `φ` and
then learn `φ` again, you get all your old beliefs back. That sounds modest, but look at this story.

1. You read in the workshop’s report that the tank of your car has a hole. So you also believe that
   the car has a defect.
2. The report turns out to belong to another car. You give up the belief that your car has a
   defect, and with it the belief about the tank.
3. You notice that a headlight is broken. So the car does have a defect.

With recovery, you now believe again that the tank has a hole. The broken headlight has nothing to
do with the tank. It is enough that it implies the sentence that you gave up. This is a theorem for
every function with the six basic postulates. Here `φ` is “there is a defect”, `χ` is “the tank has
a hole”, and `ψ` is “a headlight is broken”.
-/

example {F : Type} {L : Logic F} {K : Set F} {c : F → Set F}
    (hc : IsBasicContraction L K c) {φ χ ψ : F} (believed : χ ∈ K)
    (implies : L.Provable (L.imp ψ φ)) : χ ∈ L.expand (c φ) ψ :=
  hc.mem_expand believed implies

/-!
The reason is that a little of the old belief survives the contraction, namely the sentence “if
there is a defect, then the tank has a hole”. Examples of this kind are due to Hansson. Revision has
no such problem, because it adds something that contradicts what was given up.

# What one lesson does to the next

Back to the car that does not start. You believe that the tank is empty. Now you look at the fuel
gauge, and there is petrol. What do you believe now? The postulates say little about this, because
they are about a single change. We need to know how the first lesson has changed the order of the
worlds. Here are two proposals:

| | most plausible | second | third |
| --- | --- | --- | --- |
| before | fine | tank | battery |
| **natural** revision | tank | fine | battery |
| **lexicographic** revision | tank | battery | fine |

Natural revision moves only the most plausible worlds of the new information to the front.
Lexicographic revision puts all worlds that agree with the new information before all others.
-/

/-- The information that there is petrol in the tank. -/
abbrev petrol : Set Car := {.fine, .battery}

/-- With natural revision you now believe that the car is fine. You have forgotten that it did not
start. -/
example : ((before.natural doesNotStart).natural petrol).bel = {.fine} := by
  ext a; cases a <;> simp [State.natural, minimals, before, rank]

/-- With lexicographic revision you believe that the battery is dead. -/
example :
    ((before.lexicographic doesNotStart).lexicographic petrol).bel = {.battery} := by
  ext a; cases a <;> simp [State.lexicographic, minimals, before, rank]

/-!
Both proposals satisfy the postulates for a single change, and also the four postulates that
Darwiche and Pearl added for several changes (`State.natural_darwichePearl`,
`State.lexicographic_darwichePearl`, for finitely many worlds).

One of the four says: if the second piece of information contradicts the first, the first makes no
difference. This is only possible because a state of mind contains more than the beliefs. If it
consists only of the set `k` of worlds that you consider possible, and there are at least three
worlds, no function satisfies this postulate together with those for a single change.
-/

example {W : Type} {op : Set W → Set W → Set W} (h : IsStateRevision id op)
    {a b c : W} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ ∀ (k A B : Set W), B ⊆ Aᶜ → op (op k A) B = op k B :=
  not_dp2_of_beliefSet h hab hac hbc

end BeliefRevisionTest.Tour
