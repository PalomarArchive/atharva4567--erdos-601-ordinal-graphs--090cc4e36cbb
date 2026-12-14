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

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Ordinal.Exponential
public import Mathlib.Data.List.Infix

/-! # Ordinal graph dichotomies
Adapted from Formal Conjectures 601 at 8d74a57aadafa82413b97f04af34c2b363427eef.
Direct imports replace the database utilities. The answer is specified here,
the database variants are omitted, and a singular remainder theorem is added.
See README.md for the interpretation and limits of the classification. -/

@[expose] public section

open Cardinal Ordinal SimpleGraph

namespace Erdos601

universe u

/--
`HasPathOrIndepSetOfType α` holds for an ordinal $\alpha$ if every simple graph on
$\alpha.\mathrm{ToType}$ contains either:

1. an **infinite path** — an injective function $f : \mathbb{N} \to \alpha.\mathrm{ToType}$
   with $G.\mathrm{Adj}\, (f n)\, (f(n+1))$ for all $n$, or
2. an **independent set of order type $\alpha$** — a set $s \subseteq \alpha.\mathrm{ToType}$
   that is pairwise non-adjacent in $G$ and whose order type (under the well-order inherited
   from $\alpha$) equals $\alpha$.
-/
def HasPathOrIndepSetOfType (α : Ordinal.{u}) : Prop :=
  ∀ G : SimpleGraph α.ToType,
    (∃ f : ℕ → α.ToType, Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1))) ∨
    (∃ s : Set α.ToType, G.IsIndepSet s ∧ typeLT s = α)

namespace Words
open Set Cardinal Ordinal
open scoped Cardinal Ordinal
variable {κ : Cardinal.{u}}

/-- The initial ordinal as an ordered type. -/
abbrev K (κ : Cardinal.{u}) := κ.ord.ToType

/-- A rank below the successor cardinal, a colour and a tag. -/
abbrev Letter (κ : Cardinal.{u}) := K (Order.succ κ) × K κ × K κ
/-- Ranks strictly decrease. -/
def falls (x y : Letter κ) := y.1 < x.1

/-- A nonempty finite list with strictly decreasing ranks. -/
structure Word (κ : Cardinal.{u}) where
  stem : List (Letter κ)
  last : Letter κ
  valid : (stem ++ [last]).Pairwise falls

/-- Recover all letters including the terminal letter. -/
def letters (w : Word κ) := w.stem ++ [w.last]

/-- A proper extension whose first new colour is c. -/
def Exit (w : Word κ) (c : K κ) (v : Word κ) :=
  ∃ a : Letter κ, a.2.1 = c ∧ letters w ++ [a] <+: letters v

/-- An exit is missed at each member. -/
def Thin (S : Set (Word κ)) : Prop :=
  ∀ x ∈ S, ∃ c, ∀ y ∈ S, ¬ Exit x c y

/-- Downward closure is built into Thin, so binary unions suffice. -/
inductive ExitIdeal : Set (Word κ) → Prop
  | basic {S} : Thin S → ExitIdeal S
  | union {S T} : ExitIdeal S → ExitIdeal T → ExitIdeal (S ∪ T)

/-- A map from Y to X pulls every I-set back to a J-set. -/
def Katetov {X Y : Type u} (I : Set X → Prop) (J : Set Y → Prop) : Prop :=
  ∃ f : Y → X, ∀ S, I S → J (f ⁻¹' S)

/-- Smallness refers to inherited order type. -/
def Small (b : Ordinal.{u}) (S : Set b.ToType) := typeLT S < b

/-- A comparison of fixed families under the Katětov order on the principal terms. -/
def IdealTest (a : Ordinal.{u}) : Prop :=
  ∀ (κ : Cardinal.{u}) (γ s t : Ordinal.{u}), κ.IsRegular → ℵ₀ < κ →
    (ω ^ γ).card ≤ κ → s + (κ.ord * ω ^ γ + t) = a → t < κ.ord * ω ^ γ →
    ¬ Katetov (@ExitIdeal κ) (Small (ω ^ γ))

end Words

/-- The proposed answer is fixed in both modules. -/
def erdos_601.answer : Ordinal.{0} → Prop := Words.IdealTest

/-- Characterization by absence of the specified Katětov reductions. -/
theorem erdos_601 :
    ∀ α : Ordinal.{0}, Order.IsSuccLimit α →
      (HasPathOrIndepSetOfType α ↔
        erdos_601.answer α) := by
  sorry

/-- At singular cardinality only the terminal remainder matters. -/
theorem erdos_601.variants.singular_case (α : Ordinal.{0}) (lim : Order.IsSuccLimit α)
    (sing : α.card.IsSingular) :
    HasPathOrIndepSetOfType α ↔
      α % α.card.ord = 0 ∨ HasPathOrIndepSetOfType (α % α.card.ord) := by
  sorry

end Erdos601
