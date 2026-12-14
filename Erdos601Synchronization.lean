module
public import Erdos601Approachable

@[expose] public section


namespace Erdos601.Schedule
open Set Cardinal Ordinal ScalarFusion
open scoped Cardinal
universe u

/-- Schedules of size at most the row cardinal, chosen before arbitrary
causal rules. No approachability, club guessing or arithmetic hypothesis. -/
theorem synchronization {τ : Cardinal.{u}} (reg : τ.IsRegular)
    (lam : Ix τ → Cardinal.{u}) (regular : ∀ i, (lam i).IsRegular)
    (large : ∀ i, Order.succ (Order.succ τ) < lam i) :
    ∃ S : ∀ i, Set (Ix τ → Ix (lam i)),
      (∀ i, (S i).Nonempty ∧ #(S i) ≤ lam i) ∧
      ∀ B : Rules (fun i => Ix (lam i)), Causal B →
        ∃ q, (∀ i, q i ∈ S i) ∧ Beats B q := by
  classical
  let μ := Order.succ τ
  let Λ := Order.succ μ
  have mid : μ.IsRegular := Cardinal.isRegular_succ reg.aleph0_le
  have top : Λ.IsRegular := Cardinal.isRegular_succ mid.aleph0_le
  let z : Ix μ := Ordinal.ToType.mk
    ⟨0,Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans_le mid.aleph0_le)⟩
  have maps (v : Ix Λ) : ∃ f : Ix Λ → Ix μ, InjOn f (Iio v) := by
    have le : #(Iio v) ≤ #(Ix μ) := by
      rw [mk_ord_toType]
      exact Order.lt_succ_iff.mp (shortIndex v)
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp le
    refine ⟨fun x => if hx : x < v then e ⟨x,hx⟩ else z,?_⟩
    intro x hx y hy eq
    change x < v at hx
    change y < v at hy
    simp only [dite_eq_left hx,dite_eq_left hy] at eq
    exact congrArg Subtype.val (e.injective eq)
  choose code inj using maps
  have capacity : #(Ix Λ × Ix μ) ≤ #(Ix Λ) := by
    simp only [mk_prod, Cardinal.lift_id, Ix, mk_ord_toType]
    exact (mul_le_mul' le_rfl (Order.lt_succ μ).le).trans
      (Cardinal.mul_eq_self top.aleph0_le).le
  obtain ⟨b⟩ := (Cardinal.le_def _ _).mp capacity
  let X := Function.extend b (fun p : Ix Λ × Ix μ =>
    {x | x < p.1 ∧ code p.1 x < p.2}) (fun _ => ∅)
  have list (v : Ix Λ) (i : Ix μ) : X (b (v,i)) = {x | x < v ∧ code v x < i} := by
    unfold X
    rw [b.injective.extend_apply]
  let J := {d : Ix Λ | ∃ A, Projected τ X A d ∧ #A ≤ τ}
  have stationary (F : Ix Λ → Ix Λ) : ∃ d : J, ClosedAt F d.val := by
    obtain ⟨d,h,mem⟩ := approachable reg mid top (Order.lt_succ τ) (Order.lt_succ μ)
      (fun _ lt => Order.lt_succ_iff.mp lt) code inj (fun v i => b (v,i)) X list F
    exact ⟨⟨d,mem⟩,h⟩
  have few : #J ≤ Λ := (Cardinal.mk_set_le J).trans_eq (mk_ord_toType Λ)
  obtain ⟨S,size,win⟩ := fromApproachability reg.aleph0_le top (Order.lt_succ μ)
    few X (fun d : J => d.property.choose) Subtype.val
    (fun d => d.property.choose_spec.1) (fun d => d.property.choose_spec.2)
    stationary lam regular large
  let zero (i : Ix τ) : Ix (lam i) := Ordinal.ToType.mk
    ⟨0,Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans_le (regular i).aleph0_le)⟩
  obtain ⟨q,hq,_⟩ := win (fun _ _ => zero) (fun _ _ _ _ => rfl)
  exact ⟨S,fun i => ⟨⟨q i,hq i⟩,size i⟩,win⟩

end Erdos601.Schedule
#check Erdos601.Schedule.synchronization
#print axioms Erdos601.Schedule.synchronization
