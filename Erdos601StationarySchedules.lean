module
public import Erdos601Projection

@[expose] public section


namespace Erdos601.Schedule
open Set Cardinal Ordinal ScalarFusion
open scoped Cardinal
universe u

theorem commonClosure {Λ : Cardinal.{u}} (reg : Λ.IsRegular) (unc : ℵ₀ < Λ)
    {M : Type u} (small : #M < Λ) (F : M → Λ.ord.ToType → Λ.ord.ToType)
    (y : Λ.ord.ToType) : ∃ x, y < x ∧ ∀ i, ClosedAt (F i) x := by
  classical
  let D := Λ.ord.ToType
  let : NoMaxOrder Λ.ord.ToType := Cardinal.noMaxOrder reg.aleph0_le
  have step (a : Λ.ord.ToType) : ∃ b, a < b ∧ ∀ i, ∀ z < a, F i z < b := by
    have short : #(Iio a) < Λ := by
      have less := Cardinal.mk_Iio_lt a (by rw [Cardinal.mk_ord_toType,Ordinal.type_toType])
      rwa [Cardinal.mk_ord_toType] at less
    choose u hu using fun i => boundOfRegular reg short (fun z : Iio a => F i z.val)
    obtain ⟨v,hv⟩ := boundOfRegular reg small u
    obtain ⟨b,hb⟩ := exists_gt (max a v)
    exact ⟨b,(le_max_left _ _).trans_lt hb,fun i z hz =>
      ((hu i ⟨z,hz⟩).trans (hv i)).trans_lt ((le_max_right _ _).trans_lt hb)⟩
  choose next hn using step
  let seq : ℕ → D := Nat.rec y (fun _ a => next a)
  let U := {x : Λ.ord.ToType | ∀ n, seq n ≤ x}
  have ne : U.Nonempty := by
    obtain ⟨b,hb⟩ := boundOfRegular reg (show #(ULift.{u} ℕ) < Λ by simpa using unc)
      (fun n => seq n.down)
    exact ⟨b,fun n => hb ⟨n⟩⟩
  let x := wellFounded_lt.min U ne
  have upper : x ∈ U := wellFounded_lt.min_mem U ne
  refine ⟨x,(hn y).1.trans_le (upper 1),?_⟩
  intro i z hz
  have someN : ∃ n, z < seq n := by
    by_contra! h
    exact wellFounded_lt.not_lt_min U (show z ∈ U from h) hz
  obtain ⟨n,lt⟩ := someN
  exact ((hn (seq n)).2 i z lt).trans_le (upper (n+1))

/-- Only ordinary approachability on a stationary set is assumed.
All guessing, coding, cardinal estimates and causal synchronization follow. -/
theorem fromApproachability {τ Λ : Cardinal.{u}} (inf : ℵ₀ ≤ τ)
    (reg : Λ.IsRegular) (gap : Order.succ τ < Λ)
    {J : Type u} (few : #J ≤ Λ) (X : Λ.ord.ToType → Set Λ.ord.ToType)
    (A : J → Set Λ.ord.ToType) (d : J → Λ.ord.ToType)
    (data : ∀ z, Projected τ X (A z) (d z)) (width : ∀ z, #(A z) ≤ τ)
    (stationary : ∀ F : Λ.ord.ToType → Λ.ord.ToType, ∃ z, ClosedAt F (d z))
    (lam : τ.ord.ToType → Cardinal.{u}) (regular : ∀ i, (lam i).IsRegular)
    (large : ∀ i, Λ < lam i) :
    ∃ S : ∀ i, Set (τ.ord.ToType → (lam i).ord.ToType),
      (∀ i, #(S i) ≤ lam i) ∧
      ∀ B : Rules (fun i => (lam i).ord.ToType), Causal B →
        ∃ q, (∀ i, q i ∈ S i) ∧ Beats B q := by
  let μ := Order.succ τ
  have mreg : μ.IsRegular := Cardinal.isRegular_succ inf
  let : Nonempty μ.ord.ToType := ⟨Ordinal.ToType.mk
    ⟨0,Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans_le mreg.aleph0_le)⟩⟩
  let : NoMaxOrder μ.ord.ToType := Cardinal.noMaxOrder mreg.aleph0_le
  have room := fun z => boundOfRegular mreg ((width z).trans_lt (Order.lt_succ τ))
  have short := (Order.lt_succ τ).trans gap
  have acc (F : μ.ord.ToType → Λ.ord.ToType → Λ.ord.ToType) :
      ∃ z, ∀ y < d z, ∃ x < d z, y < x ∧ ∀ i, ClosedAt (F i) x := by
    choose next hn using commonClosure reg (inf.trans_lt short)
      ((Cardinal.mk_ord_toType μ).trans_lt gap) F
    obtain ⟨z,hz⟩ := stationary next
    exact ⟨z,fun y hy => ⟨next y,hz y hy,hn y⟩⟩
  obtain ⟨p,mono,le,hp⟩ := projection (A := A) (d := d) room
    (fun z => (data z).unbounded) acc
  let K := {z : J | ∀ y < d z, ∃ x ∈ A z, y < p x}
  refine regularFamilies reg short ((Cardinal.mk_set_le K).trans few)
    (fun b => p '' X b) (fun z : K => p '' A z.val) (fun z => d z.val)
    (fun z => projectData (data z.val) p mono le z.property) ?_ lam regular large
  intro F
  obtain ⟨z,hz,h⟩ := hp F
  refine ⟨⟨z,hz⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx

end Erdos601.Schedule
#print axioms Erdos601.Schedule.fromApproachability
