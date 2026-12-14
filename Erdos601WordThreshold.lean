module
public import Erdos601WordTheorem
public import Mathlib.SetTheory.Cardinal.Ordinal

@[expose] public section

namespace Erdos601.Words
open Set Cardinal Ordinal
open scoped Cardinal Ordinal
universe u
variable {κ : Cardinal.{u}} {J V : Type u}

theorem threshold (reg : κ.IsRegular) (unc : ℵ₀ < κ) :
    Partition (κ.ord ^ (ω + 2 : Ordinal.{u})) ↔ Test κ (κ.ord ^ (ω + 2 : Ordinal.{u})) := by
  have base : ω ≤ κ.ord := by
    rw [← Cardinal.ord_aleph0]
    exact Cardinal.ord_le_ord.mpr unc.le
  have small : (ω + 2 : Ordinal.{u}).card ≤ κ := by
    rw [Ordinal.card_add,Ordinal.card_omega0]
    simpa using unc.le
  have size := (Ordinal.card_opow_le_of_omega0_le_left base (ω + 2)).trans
    (max_le (Cardinal.card_ord κ).le small)
  have h := partition_iff reg unc size
  rwa [← Ordinal.opow_one_add, ← add_assoc, Ordinal.one_add_omega0] at h

theorem larson : Partition (ω₁ ^ (ω + 2 : Ordinal.{u})) ↔
    Test ℵ₁ (ω₁ ^ (ω + 2 : Ordinal.{u})) := by
  have reg : (ℵ₁ : Cardinal.{u}).IsRegular := by
    rw [← Cardinal.succ_aleph0]
    exact Cardinal.isRegular_succ le_rfl
  simpa only [Cardinal.ord_aleph] using threshold reg Cardinal.aleph0_lt_aleph_one

end Erdos601.Words
#check Erdos601.Words.larson
#print axioms Erdos601.Words.larson
