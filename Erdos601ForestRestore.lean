module
public import Erdos601ScalarFusion
public import Mathlib.SetTheory.Cardinal.Regular

@[expose] public section


namespace Erdos601.ForestRestore
open Set Cardinal Ordinal BatchRestore ScalarFusion
open scoped Cardinal Ordinal
universe u
variable {I Y V : Type u} [LinearOrder V] [WellFoundedLT V]

/-- The remaining vertices of one domain, after testing all currently live
vertices by the tag of their own batch. -/
def residual (p : V → List V) (U : Set V) {L : I → Type u}
    (batch : U → I) (tag : ∀ a, L (batch a)) (q : ∀ i, L i) (R : Set V) : Set R :=
  {x | ∀ a : U, tag a = q (batch a) → a.val ≠ x.val ∧
    ¬ (pathComparability p).Adj a.val x.val}

/-- Actual prefix forests. No abstract separation, hit uniqueness,
exceptional-set estimate or coordinate boundedness assumptions. -/
theorem stage {κ : Cardinal.{u}} (unc : ℵ₀ < κ)
    (p : V → List V) (last : ∀ x, (p x).getLast? = some x)
    (U : Set V) (small : #U < κ) (anti : GraphIndependent (pathComparability p) U)
    (R : Y → Set V) (γ : Y → Ordinal.{u}) (full : ∀ y, inheritedType (R y) = ω ^ γ y)
    (size : ∀ y, #(R y) = κ)
    (active : I → Set Y) (lam : I → Cardinal.{u}) (reg : ∀ i, (lam i).IsRegular)
    (few : ∀ i, #(active i) < lam i)
    (batch : U → I) (tag : ∀ a, (lam (batch a)).ord.ToType)
    (birth : ∀ y (a : U), y ∉ active (batch a) → ∀ x : R y,
      a.val ≠ x.val ∧ ¬ (pathComparability p).Adj a.val x.val) :
    ∃ b : ∀ i, (lam i).ord.ToType, ∀ q : ∀ i, (lam i).ord.ToType,
      (∀ i, b i < q i) → ∀ y,
        inheritedType (residual p U (L := fun i => (lam i).ord.ToType)
          batch tag q (R y)) = ω ^ γ y := by
  classical
  have room (i : I) (f : active i → (lam i).ord.ToType) : ∃ b, ∀ y, f y ≤ b := by
    have cap : #(active i) < (lam i).ord.cof := by rw [(reg i).cof_ord]; exact few i
    have lt : (⨆ y, (f y : Ordinal)) < (lam i).ord :=
      Ordinal.iSup_lt_of_lt_cof cap (fun y => (f y).toOrd.property)
    refine ⟨Ordinal.ToType.mk ⟨_,lt⟩,fun y => ?_⟩
    apply Ordinal.ToType.mk.symm.le_iff_le.mp
    rw [OrderIso.symm_apply_apply]
    exact Ordinal.le_iSup (fun z => (f z : Ordinal)) y
  let zero (i : I) := Ordinal.ToType.mk (o := (lam i).ord)
    ⟨0,Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans_le (reg i).aleph0_le)⟩
  let hit (y : Y) (a : U) (x : R y) := a.val = x.val ∨ PathAncestor p a.val x.val
  have unique (y : Y) (a b : U) (x : R y) (ha : hit y a x) (hb : hit y b x) : a = b := by
    have no := anti a.property b.property
    apply Subtype.ext
    rcases ha with ea | pa <;> rcases hb with eb | pb
    · exact ea.trans eb.symm
    · exact (no (Or.inr (ea.symm ▸ pb))).elim
    · exact (no (Or.inl (eb.symm ▸ pa))).elim
    · exact (PathAncestor.predecessor_comparable pa pb).resolve_right no
  let E (y : Y) := ⋃ a : U, {x : R y | x.val ∈ p a.val}
  have low (y : Y) : inheritedType (E y) < ω ^ γ y := by
    have finite (a : U) : #({x : R y | x.val ∈ p a.val} : Set (R y)) ≤ ℵ₀ :=
      Cardinal.le_aleph0_iff_set_countable.mpr
        ((List.finite_toSet (p a.val)).preimage Subtype.val_injective.injOn).countable
    have less : #(E y) < κ := by
      let c := max #U ℵ₀
      calc
        #(E y) ≤ #U * ⨆ a : U, #({x : R y | x.val ∈ p a.val} : Set (R y)) :=
          Cardinal.mk_iUnion_le _
        _ ≤ c * c := mul_le_mul' (le_max_left _ _)
          (ciSup_le' fun a => (finite a).trans (le_max_right _ _))
        _ = c := Cardinal.mul_eq_self (le_max_right _ _)
        _ < κ := max_lt small unc
    rw [← full y]
    apply lt_of_le_of_ne (OrderEmbedding.subtype (· ∈ E y)).ltEmbedding.ordinal_type_le
    intro eq
    have h := congrArg Ordinal.card eq
    change (typeLT (E y)).card = (typeLT (R y)).card at h
    rw [Ordinal.card_type, Ordinal.card_type, size] at h
    exact less.ne h
  let S (y : Y) (q : ∀ i, (lam i).ord.ToType) :=
    {a : U | y ∈ active (batch a) ∧ tag a = q (batch a)}
  have sep (y : Y) (q r : ∀ i, (lam i).ord.ToType)
      (diff : ∀ i, y ∈ active i → q i ≠ r i) : Disjoint (S y q) (S y r) :=
    disjoint_left.mpr fun a ha hb => diff (batch a) ha.1 (ha.2.symm.trans hb.2)
  obtain ⟨b,hb⟩ := tail_restore active room zero (fun y => ↥(R y)) γ full hit unique E low S sep
  refine ⟨b,fun q hq y => le_antisymm
    ((OrderEmbedding.subtype _).ltEmbedding.ordinal_type_le.trans (full y).le) ?_⟩
  rw [← hb q hq y]
  apply Ordinal.type_mono
  intro x hx a eq
  by_cases live : y ∈ active (batch a)
  · have never : ¬ hit y a x := fun h => hx.2 ⟨a,⟨live,eq⟩,h⟩
    refine ⟨fun h => never (Or.inl h),?_⟩
    rintro (below | above)
    · exact never (Or.inr below)
    · exact hx.1 (mem_iUnion.mpr ⟨a,above.1.subset (List.mem_of_getLast? (last x.val))⟩)
  · exact birth y a live x

end Erdos601.ForestRestore
#print axioms Erdos601.ForestRestore.stage
