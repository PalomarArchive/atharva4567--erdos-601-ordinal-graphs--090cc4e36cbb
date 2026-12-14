module
public import Erdos601WordHead
public import Erdos601WordThreshold
public import Erdos601SingularTheorem
public import Erdos601Theorem

@[expose] public section


namespace Erdos601.Words
open Set Cardinal Ordinal
open scoped Cardinal Ordinal
universe u
variable {κ : Cardinal.{u}} {J V : Type u}

/-- The only tests are ordinal sequence tests on regular uncountable tails. -/
def TailTest (a : Ordinal.{u}) : Prop :=
  ∀ s b : Ordinal.{u}, s + b = a → b.card.IsRegular → ℵ₀ < b.card →
    Test b.card (b / b.card.ord)

theorem tail_criterion (a : Ordinal.{u}) (lim : Order.IsSuccLimit a) :
    Partition a ↔ TailTest a := by
  constructor
  · intro h s b eq reg unc
    have pos := aleph0_pos.trans unc
    have tail : Partition b := partition_remainder (eq.symm ▸ h : Partition (s+b))
    have sum : Partition (b.card.ord * (b / b.card.ord) + b % b.card.ord) := by
      rwa [Ordinal.div_add_mod]
    exact of_partition pos (multiplePart unc.le
      (Ordinal.mod_lt _ (Cardinal.ord_pos.mpr pos).ne') sum)
  induction a using (wellFounded_lt (α := Ordinal.{u})).induction with
  | h a ih =>
    intro test
    by_cases cnt : a.card ≤ ℵ₀
    · exact null_covering_partition a lim (cnt.trans_lt aleph0_lt_fairCantorCovNull)
    have unc := lt_of_not_ge cnt
    let k := a.card
    let b := a / k.ord
    let t := a % k.ord
    have pos : 0 < k.ord := Cardinal.ord_pos.mpr (aleph0_pos.trans unc)
    have eq : k.ord * b + t = a := Ordinal.div_add_mod a k.ord
    have small : t < k.ord := Ordinal.mod_lt _ pos.ne'
    have bp : 0 < b := (Ordinal.div_pos pos.ne').mpr (Cardinal.ord_le.mpr le_rfl)
    have head : Partition (k.ord * b) := by
      have le : k.ord * b ≤ a := Ordinal.mul_div_le _ _
      by_cases reg : k.IsRegular
      · have cap : b.card ≤ k := Ordinal.card_le_card ((Ordinal.le_mul_right b pos).trans le)
        exact to_partition reg unc cap (test 0 a (zero_add _) reg unc)
      have sing : k.IsSingular := ⟨unc.le,fun h => reg ⟨unc.le,h.ge⟩⟩
      exact singular_multiple sing b (Ordinal.card_le_card le)
    rw [← eq]
    by_cases hz : t = 0
    · rwa [hz,add_zero]
    have lt : Order.IsSuccLimit t :=
      (Ordinal.isSuccLimit_add_iff.mp (show Order.IsSuccLimit (k.ord * b + t) by rwa [eq])).resolve_right
        (fun h => hz h.1)
    apply Sums.partition_add
      (Ordinal.isSuccLimit_mul_left (Cardinal.isSuccLimit_ord unc.le) bp) lt head
    apply ih t (small.trans_le (Cardinal.ord_le.mpr le_rfl)) lt
    intro x y e
    exact test (k.ord * b + x) y (by rw [add_assoc,e,eq])
end Erdos601.Words
#check Erdos601.Words.tail_criterion
#print axioms Erdos601.Words.tail_criterion
