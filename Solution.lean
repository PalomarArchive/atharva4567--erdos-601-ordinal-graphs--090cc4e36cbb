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
public import Erdos601WordClassification

/-! # Ordinal graph dichotomies
Adapted from Formal Conjectures 601 at 8d74a57aadafa82413b97f04af34c2b363427eef.
Direct imports replace the database utilities. The answer is specified here,
the database variants are omitted, and a singular remainder theorem is added.
See README.md for the interpretation and limits of the classification. -/

@[expose] public section

open Cardinal Ordinal SimpleGraph

namespace Erdos601

universe u

/- The graph definition is in Erdos601WordIdeal alongside the order-type test. -/
/-- The proposed answer is fixed in both modules. -/
def erdos_601.answer : Ordinal.{0} → Prop := Words.IdealTest

theorem partition_iff_upstream_property (α : Ordinal.{u}) :
    Erdos601.Partition α ↔ HasPathOrIndepSetOfType α := by
  classical
  constructor
  · intro hp G
    by_cases hr : ∃ f : ℕ → α.ToType,
        Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1))
    · exact Or.inl hr
    · obtain ⟨s, hs, ht⟩ := hp G hr
      refine Or.inr ⟨s, ?_, ht⟩
      exact fun _ hx _ hy _ ↦ hs hx hy
  · intro hp G hr
    obtain hpath | ⟨s, hs, ht⟩ := hp G
    · exact False.elim (hr hpath)
    · refine ⟨s, ?_, ht⟩
      intro x y hx hy hxy
      exact hs hx hy hxy.ne hxy

theorem upstream_all_universes (α : Ordinal.{u}) (h : Order.IsSuccLimit α) :
    HasPathOrIndepSetOfType α ↔ Words.IdealTest α :=
  (partition_iff_upstream_property α).symm.trans (Words.ideal_classification α h)

/-- Characterization by absence of the specified Katětov reductions. -/
theorem erdos_601 :
    ∀ α : Ordinal.{0}, Order.IsSuccLimit α →
      (HasPathOrIndepSetOfType α ↔
        erdos_601.answer α) := by
  exact upstream_all_universes

/-- At singular cardinality only the terminal remainder matters. -/
theorem erdos_601.variants.singular_case (α : Ordinal.{0}) (lim : Order.IsSuccLimit α)
    (sing : α.card.IsSingular) :
    HasPathOrIndepSetOfType α ↔
      α % α.card.ord = 0 ∨ HasPathOrIndepSetOfType (α % α.card.ord) := by
  exact (partition_iff_upstream_property α).symm.trans
    ((singular_remainder_iff α lim sing).trans
      (or_congr Iff.rfl (partition_iff_upstream_property _)))

end Erdos601
