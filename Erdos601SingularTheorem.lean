module
public import Erdos601SingularSelection
public import Erdos601FiniteSums
public import Erdos601Remainder

@[expose] public section


namespace Erdos601
open Set Ordinal Cardinal
open scoped Ordinal Cardinal
universe u
variable {κ : Cardinal.{u}}

private theorem zeroPartition : Partition (0 : Ordinal.{u}) := by
  intro G _
  exact ⟨∅,fun _ _ h => h.elim,by simp⟩

private theorem singular_fixed (sing : κ.IsSingular) : ω ^ κ.ord = κ.ord := by
  have unc := (Cardinal.isRegular_cof (Cardinal.isSuccLimit_ord sing.aleph0_le)).aleph0_le.trans_lt
    sing.cof_ord_lt
  apply le_antisymm _ (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.le_apply
  apply (Ordinal.opow_le_of_isSuccLimit Ordinal.omega0_ne_zero
    (Cardinal.isSuccLimit_ord sing.aleph0_le)).2
  intro a ha
  apply le_of_lt
  rw [Cardinal.lt_ord]
  apply (Ordinal.card_opow_le_of_omega0_le_left le_rfl a).trans_lt
  rw [Ordinal.card_omega0]
  exact max_lt unc (Cardinal.lt_ord.mp ha)

/-- All left multiples of a singular initial ordinal of size at most the base. -/
theorem singular_multiple (sing : κ.IsSingular) (β : Ordinal.{u})
    (size : (κ.ord * β).card ≤ κ) : Partition (κ.ord * β) := by
  induction β using (wellFounded_lt (α := Ordinal.{u})).induction with
  | h β ih =>
    by_cases zero : β = 0
    · rw [zero,mul_zero]; exact zeroPartition
    let γ := Ordinal.log ω β
    let t := β - ω ^ γ
    let a := κ.ord * ω ^ γ
    let b := κ.ord * t
    have sum : a + b = κ.ord * β := by
      unfold a b t γ
      rw [← mul_add,Ordinal.add_sub_cancel_of_le (Ordinal.opow_log_le_self ω zero)]
    have lower : κ.ord ≤ a := by
      have pos := Ordinal.opow_pos γ Ordinal.omega0_pos
      exact Ordinal.le_mul_left _ pos
    have card : a.card = κ := le_antisymm
      ((Ordinal.card_le_card ((show a ≤ a + b from le_self_add).trans_eq sum)).trans size)
      (Cardinal.ord_le.mp lower)
    have power : a = ω ^ (κ.ord + γ) := by rw [Ordinal.opow_add,singular_fixed sing]
    have left : Partition a := by
      rw [power]
      apply Schedule.singularPower
      rw [← power,card]
      exact sing
    rw [← sum]
    by_cases tz : t = 0
    · rw [show b = 0 by simp [b,tz],add_zero]; exact left
    have right : Partition b := ih t (Ordinal.sub_omega0_opow_log_lt zero)
      ((Ordinal.card_le_card ((show b ≤ a + b from le_add_self).trans_eq sum)).trans size)
    exact Sums.partition_add
      (Ordinal.isSuccLimit_mul_left (Cardinal.isSuccLimit_ord sing.aleph0_le)
        (Ordinal.opow_pos γ Ordinal.omega0_pos))
      (Ordinal.isSuccLimit_mul_left (Cardinal.isSuccLimit_ord sing.aleph0_le)
        (pos_iff_ne_zero.mpr tz)) left right

/-- The remainder equivalence, in the full universe-polymorphic graph formulation.
Only the size bound on the sum is needed for this stronger version. -/
theorem singular_sum_iff (sing : κ.IsSingular) (β ρ : Ordinal.{u})
    (lim : Order.IsSuccLimit (κ.ord * β + ρ)) (size : (κ.ord * β + ρ).card ≤ κ) :
    Partition (κ.ord * β + ρ) ↔ ρ = 0 ∨ Partition ρ := by
  refine ⟨fun h => Or.inr (partition_remainder h),?_⟩
  have left := singular_multiple sing β ((Ordinal.card_le_card
    (show κ.ord * β ≤ κ.ord * β + ρ from le_self_add)).trans size)
  intro h
  by_cases rz : ρ = 0
  · rw [rz,add_zero]; exact left
  have right := h.resolve_left rz
  by_cases bz : β = 0
  · rw [bz,mul_zero,zero_add]; exact right
  exact Sums.partition_add
    (Ordinal.isSuccLimit_mul_left (Cardinal.isSuccLimit_ord sing.aleph0_le)
      (pos_iff_ne_zero.mpr bz))
    ((Ordinal.isSuccLimit_add_iff.mp lim).resolve_right (fun h => rz h.1)) left right

/-- Erdős 601 at every singular cardinal, with the canonical ordinal remainder. -/
theorem singular_remainder_iff (α : Ordinal.{u}) (lim : Order.IsSuccLimit α)
    (sing : α.card.IsSingular) :
    Partition α ↔ α % α.card.ord = 0 ∨ Partition (α % α.card.ord) := by
  have eq : α.card.ord * (α / α.card.ord) + α % α.card.ord = α :=
    Ordinal.div_add_mod α α.card.ord
  have result := singular_sum_iff sing (α / α.card.ord) (α % α.card.ord)
    ((congrArg Order.IsSuccLimit eq).mpr lim) (congrArg Ordinal.card eq).le
  exact (iff_of_eq (congrArg Partition eq)).symm.trans result

end Erdos601
#check Erdos601.singular_multiple
#print axioms Erdos601.singular_multiple
#check Erdos601.singular_sum_iff
#print axioms Erdos601.singular_sum_iff
#check Erdos601.singular_remainder_iff
#print axioms Erdos601.singular_remainder_iff
