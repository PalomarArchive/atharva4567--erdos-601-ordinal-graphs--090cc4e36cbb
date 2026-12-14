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
public import Erdos601WordArbitrary
public import Mathlib.Combinatorics.SimpleGraph.Clique

@[expose] public section

/-! The graph statement is adapted from Formal Conjectures 601 at
8d74a57aadafa82413b97f04af34c2b363427eef. Keeping the two inherited order type
definitions in one module gives the same auxiliary proofs as Challenge. -/
namespace Erdos601
open Cardinal Ordinal SimpleGraph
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

end Erdos601

namespace Erdos601.Words
open Set Cardinal Ordinal
open scoped Cardinal Ordinal
universe u
variable {κ : Cardinal.{u}} {J V : Type u}

/-- An exit is missed at each member. -/
def Thin (S : Set (Word κ)) : Prop :=
  ∀ x ∈ S, ∃ c, ∀ y ∈ S, ¬ Exit x c y

/-- Downward closure is built into Thin, so binary unions suffice. -/
inductive ExitIdeal : Set (Word κ) → Prop
  | basic {S} : Thin S → ExitIdeal S
  | union {S T} : ExitIdeal S → ExitIdeal T → ExitIdeal (S ∪ T)

theorem downward {S T : Set (Word κ)} (h : ExitIdeal T) (sub : S ⊆ T) : ExitIdeal S := by
  induction h generalizing S with
  | basic h =>
    apply ExitIdeal.basic
    intro x hx
    obtain ⟨c,e⟩ := h x (sub hx)
    exact ⟨c,fun y hy => e y (sub hy)⟩
  | @union U W _ _ a b =>
    have eq : S = (S ∩ U) ∪ (S ∩ W) := by
      rw [← inter_union_distrib_left,inter_eq_self_of_subset_left sub]
    exact eq.symm ▸ (ExitIdeal.union (a (S := S ∩ U) inter_subset_right)
      (b (S := S ∩ W) inter_subset_right))

def Katetov {X Y : Type u} (I : Set X → Prop) (J : Set Y → Prop) : Prop :=
  ∃ f : Y → X, ∀ S, I S → J (f ⁻¹' S)

def Small (b : Ordinal.{u}) (S : Set b.ToType) := typeLT S < b

theorem ideal_iff {b : Ordinal.{u}} (reg : κ.IsRegular) (unc : ℵ₀ < κ)
    (size : b.card ≤ κ) (power : ∃ γ : Ordinal.{u}, b = ω ^ γ) :
    Partition (κ.ord * b) ↔ ¬ Katetov (@ExitIdeal κ) (Small b) := by
  constructor
  · rintro h ⟨w,red⟩
    obtain ⟨S,full,avoid⟩ := arbitrary unc.le size h w
    have thin : Thin (w '' S) := by
      rintro _ ⟨i,hi,rfl⟩
      obtain ⟨c,hc⟩ := avoid i hi
      refine ⟨c,?_⟩
      rintro _ ⟨j,hj,rfl⟩
      exact hc j hj
    have sub : S ⊆ w ⁻¹' (w '' S) := subset_preimage_image w S
    exact ((Ordinal.type_mono sub).trans_lt (red _ (.basic thin))).ne full
  · intro h
    apply to_partition reg unc size
    intro w _
    by_contra miss
    apply h
    refine ⟨w,?_⟩
    intro A mem
    induction mem with
    | @basic S th =>
      apply lt_of_le_of_ne ((OrderEmbedding.subtype _).ltEmbedding.ordinal_type_le.trans_eq
        (type_toType b))
      exact fun eq => miss ⟨w ⁻¹' S,eq,fun i hi => by
        obtain ⟨c,hc⟩ := th _ hi
        exact ⟨c,fun j hj => hc _ hj⟩⟩
    | @union U V _ _ ih jh =>
      rw [preimage_union]
      apply lt_of_le_of_ne ((OrderEmbedding.subtype _).ltEmbedding.ordinal_type_le.trans_eq
        (type_toType b))
      intro eq
      obtain ⟨γ,p⟩ := power
      rcases omega_power_union γ _ _ (eq.trans p) with a|a
      · exact (show typeLT (w ⁻¹' U) < b from ih).ne (a.trans p.symm)
      · exact (show typeLT (w ⁻¹' V) < b from jh).ne (a.trans p.symm)

end Erdos601.Words
#print axioms Erdos601.Words.ideal_iff
