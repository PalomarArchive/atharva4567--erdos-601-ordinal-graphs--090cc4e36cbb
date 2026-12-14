module
public import Erdos601WordUniversal
public import Erdos601WordIdeal

@[expose] public section

namespace Erdos601.Words
open Set Cardinal Ordinal
open scoped Cardinal Ordinal
universe u
variable {κ : Cardinal.{u}} {J V : Type u}

private theorem fixed (unc : ℵ₀ < κ) : ω ^ κ.ord = κ.ord := by
  apply le_antisymm _ (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.le_apply
  apply (Ordinal.opow_le_of_isSuccLimit Ordinal.omega0_ne_zero
    (Cardinal.isSuccLimit_ord unc.le)).2
  intro a ha
  apply le_of_lt
  rw [Cardinal.lt_ord]
  apply (Ordinal.card_opow_le_of_omega0_le_left le_rfl a).trans_lt
  rw [Ordinal.card_omega0]
  exact max_lt unc (Cardinal.lt_ord.mp ha)

private theorem lastCopy {a p : Ordinal.{u}} (le : p ≤ a) (lt : a - p < a) :
    ∃ s t, s + (p + t) = a ∧ t < p := by
  induction a using (wellFounded_lt (α := Ordinal.{u})).induction with
  | h a ih =>
    have eq := Ordinal.add_sub_cancel_of_le le
    rcases lt_or_ge (a-p) p with h|h
    · exact ⟨0,a-p,by rw [zero_add,eq],h⟩
    have smaller : a-p-p < a-p := (Ordinal.sub_lt_of_le h).mpr (lt.trans_eq eq.symm)
    obtain ⟨s,t,e,k⟩ := ih (a-p) lt h smaller
    exact ⟨p+s,t,by rw [add_assoc,e,eq],k⟩

/-- A comparison of fixed families under the Katětov order on the principal terms. -/
def IdealTest (a : Ordinal.{u}) : Prop :=
  ∀ (κ : Cardinal.{u}) (γ s t : Ordinal.{u}), κ.IsRegular → ℵ₀ < κ →
    (ω ^ γ).card ≤ κ → s + (κ.ord * ω ^ γ + t) = a → t < κ.ord * ω ^ γ →
    ¬ Katetov (@ExitIdeal κ) (Small (ω ^ γ))

theorem ideal_classification (a : Ordinal.{u}) (lim : Order.IsSuccLimit a) :
    Partition a ↔ IdealTest a := by
  constructor
  · intro part κ γ s t reg unc size eq tail
    apply (ideal_iff reg unc size ⟨γ,rfl⟩).mp
    rw [← eq] at part
    apply headPart (partition_remainder part)
    have pr : IsPrincipal (· + ·) (κ.ord * ω ^ γ) := by
      have e : κ.ord * ω ^ γ = ω ^ (κ.ord + γ) := by rw [opow_add,fixed unc]
      rw [e]
      exact isPrincipal_add_omega0_opow _
    exact fun _ h => pr h tail
  induction a using (wellFounded_lt (α := Ordinal.{u})).induction with
  | h a ih =>
    intro test
    let δ := Ordinal.log ω a
    let p := ω ^ δ
    have le : p ≤ a := Ordinal.opow_log_le_self ω lim.ne_bot
    have lt : a - p < a := Ordinal.sub_omega0_opow_log_lt lim.ne_bot
    have eq : p + (a-p) = a := Ordinal.add_sub_cancel_of_le le
    have dp : 0 < δ := Ordinal.log_pos Ordinal.one_lt_omega0 lim.ne_bot
      (Ordinal.omega0_le_of_isSuccLimit lim)
    have lp : Order.IsSuccLimit p := Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 dp.ne'
    have part : Partition p := by
      by_cases cnt : p.card ≤ ℵ₀
      · exact null_covering_partition p lp (cnt.trans_lt aleph0_lt_fairCantorCovNull)
      let k := p.card
      have unc : ℵ₀ < k := lt_of_not_ge cnt
      have base : k.ord ≤ δ := by
        apply Cardinal.ord_le.mpr
        have bound : k ≤ max ℵ₀ δ.card := by
          simpa only [Ordinal.card_omega0] using
            (Ordinal.card_opow_le_of_omega0_le_left le_rfl δ)
        exact (le_max_iff.mp bound).resolve_left unc.not_ge
      let γ := δ - k.ord
      have e : k.ord * ω ^ γ = p := by
        have s : k.ord + γ = δ := Ordinal.add_sub_cancel_of_le base
        calc
          _ = ω ^ (k.ord + γ) := by rw [opow_add,fixed unc]
          _ = p := by rw [s]
      have size : (ω ^ γ).card ≤ k := Ordinal.card_le_card
        ((Ordinal.le_mul_right _ (Cardinal.ord_pos.mpr (aleph0_pos.trans unc))).trans_eq e)
      rw [← e]
      by_cases reg : k.IsRegular
      · obtain ⟨s,t,st,short⟩ := lastCopy le lt
        exact (ideal_iff reg unc size ⟨γ,rfl⟩).mpr
          (test k γ s t reg unc size (by rwa [e]) (by rwa [e]))
      have sing : k.IsSingular := ⟨unc.le,fun h => reg ⟨unc.le,h.ge⟩⟩
      exact singular_multiple sing _ (by rw [e])
    rcases le.eq_or_lt with same | smaller
    · exact same ▸ part
    have tail := Ordinal.isSuccLimit_sub lim.isSuccPrelimit smaller
    have right : Partition (a-p) := by
      apply ih _ lt tail
      intro κ γ s t reg unc size st small
      exact test κ γ (p+s) t reg unc size (by rw [add_assoc,st,eq]) small
    exact eq ▸ Sums.partition_add lp tail part right

theorem threshold_ideal (reg : κ.IsRegular) (unc : ℵ₀ < κ) :
    Partition (κ.ord ^ (ω + 2 : Ordinal.{u})) ↔
      ¬ Katetov (@ExitIdeal κ) (Small (κ.ord ^ (ω + 2 : Ordinal.{u}))) := by
  have base : ω ≤ κ.ord := by
    rw [← Cardinal.ord_aleph0]
    exact Cardinal.ord_le_ord.mpr unc.le
  have small : (ω + 2 : Ordinal.{u}).card ≤ κ := by
    rw [Ordinal.card_add,Ordinal.card_omega0]
    simpa using unc.le
  have size := (Ordinal.card_opow_le_of_omega0_le_left base (ω + 2)).trans
    (max_le (Cardinal.card_ord κ).le small)
  have h := ideal_iff reg unc size ⟨κ.ord * (ω+2),by rw [Ordinal.opow_mul,fixed unc]⟩
  rwa [← Ordinal.opow_one_add, ← add_assoc, Ordinal.one_add_omega0] at h

theorem larson_ideal : Partition (ω₁ ^ (ω + 2 : Ordinal.{u})) ↔
    ¬ Katetov (@ExitIdeal (ℵ₁ : Cardinal.{u})) (Small (ω₁ ^ (ω + 2 : Ordinal.{u}))) := by
  rw [← Cardinal.ord_aleph]
  exact threshold_ideal
    (Cardinal.isRegular_aleph_one.{u}) Cardinal.aleph0_lt_aleph_one

end Erdos601.Words
#check Erdos601.Words.larson_ideal
#print axioms Erdos601.Words.larson_ideal
#check Erdos601.Words.ideal_classification
#print axioms Erdos601.Words.ideal_classification
