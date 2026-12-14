module
public import Erdos601Schedule
public import Mathlib.SetTheory.Cardinal.Regular

@[expose] public section


namespace Erdos601.Schedule
open Set Cardinal Ordinal PrefixCodes ScalarFusion
open scoped Cardinal
universe u

theorem boundOfRegular {c : Cardinal.{u}} (reg : c.IsRegular) {T : Type u}
    (short : #T < c) (f : T → c.ord.ToType) : ∃ b, ∀ t, f t ≤ b := by
  have cap : #T < c.ord.cof := by rw [reg.cof_ord]; exact short
  have lt : (⨆ y, (f y : Ordinal)) < c.ord :=
    Ordinal.iSup_lt_of_lt_cof cap (fun y => (f y).toOrd.property)
  refine ⟨Ordinal.ToType.mk ⟨_,lt⟩,fun y => ?_⟩
  apply Ordinal.ToType.mk.symm.le_iff_le.mp
  rw [OrderIso.symm_apply_apply]
  exact Ordinal.le_iSup (fun z => (f z : Ordinal)) y

/-- Data downstream of projection. No thinning, schedule or causal
domination hypothesis is included. -/
structure Projected {D : Type u} [LinearOrder D] [WellFoundedLT D] (τ : Cardinal.{u}) (X : D → Set D)
    (A : Set D) (d : D) : Prop where
  below : ∀ x ∈ A, x < d
  unbounded : ∀ y < d, ∃ x ∈ A, y < x
  cofinality : τ ≤ (typeLT A).cof
  codes : ∀ v ∈ A, ∃ b < d, X b = {x ∈ A | x < v}

theorem availableOfProjected {D : Type u} [LinearOrder D] [WellFoundedLT D]
    {τ : Cardinal.{u}} {X : D → Set D} {A : Set D} {d : D}
    (h : Projected τ X A d) : Available (I := τ.ord.ToType) X A := by
  classical
  intro j f
  let U := {x : A | ∀ k hk, f k hk < x}
  have ne : U.Nonempty := by
    by_contra empty
    have cofinal : IsCofinal (range (fun k : Iio j => f k.val k.property)) := by
      intro x
      by_contra bad
      apply empty
      refine ⟨x, fun k hk => lt_of_not_ge (fun le => bad ?_)⟩
      exact ⟨_,mem_range_self (⟨k,hk⟩ : Iio j),le⟩
    have low := Order.cof_le cofinal
    have short : #(Iio j) < τ := by
      have less := Cardinal.mk_Iio_lt j (by rw [Cardinal.mk_ord_toType,Ordinal.type_toType])
      rwa [Cardinal.mk_ord_toType] at less
    have cf : τ ≤ Order.cof A := by simpa only [Ordinal.cof_type] using h.cofinality
    exact short.not_ge (cf.trans (low.trans Cardinal.mk_range_le))
  let v := wellFounded_lt.min U ne
  have hv : v ∈ U := wellFounded_lt.min_mem U ne
  obtain ⟨b,hb,code⟩ := h.codes v.val v.property
  obtain ⟨x,hx,lt⟩ := h.unbounded (max b v.val) (max_lt hb (h.below v.val v.property))
  refine ⟨⟨x,hx⟩,max b v.val,lt,fun k hk => le_trans
    (show (f k hk).val ≤ v.val from (hv k hk).le) (le_max_right _ _),
    b,le_max_left _ _,code.trans ?_⟩
  ext y
  constructor
  · rintro ⟨hy,yv⟩
    refine ⟨hy,?_⟩
    by_contra! fail
    exact wellFounded_lt.not_lt_min U (show (⟨y,hy⟩ : A) ∈ U from fail) yv
  · rintro ⟨hy,k,hk,le⟩
    exact ⟨hy,le.trans_lt (show (f k hk).val < v.val from hv k hk)⟩

theorem regularFamilies {τ Λ : Cardinal.{u}} (reg : Λ.IsRegular) (small : τ < Λ)
    {J : Type u} (few : #J ≤ Λ) (X : Λ.ord.ToType → Set Λ.ord.ToType)
    (A : J → Set Λ.ord.ToType) (d : J → Λ.ord.ToType)
    (data : ∀ z, Projected τ X (A z) (d z))
    (guess : ∀ F : Λ.ord.ToType → Λ.ord.ToType, ∃ z, ∀ x ∈ A z, ∀ y < x, F y < x)
    (lam : τ.ord.ToType → Cardinal.{u}) (regular : ∀ i, (lam i).IsRegular)
    (large : ∀ i, Λ < lam i) :
    ∃ S : ∀ i, Set (τ.ord.ToType → (lam i).ord.ToType),
      (∀ i, #(S i) ≤ lam i) ∧
      ∀ B : Rules (fun i => (lam i).ord.ToType), Causal B →
        ∃ q, (∀ i, q i ∈ S i) ∧ Beats B q := by
  let : Nonempty Λ.ord.ToType := ⟨Ordinal.ToType.mk
    ⟨0,Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans_le reg.aleph0_le)⟩⟩
  let : NoMaxOrder Λ.ord.ToType := Cardinal.noMaxOrder reg.aleph0_le
  let : ∀ i, NoMaxOrder (lam i).ord.ToType :=
    fun i => Cardinal.noMaxOrder (regular i).aleph0_le
  have room := fun i => boundOfRegular (regular i) ((mk_ord_toType Λ).trans_lt (large i))
  let zero (i : τ.ord.ToType) := Ordinal.ToType.mk (o := (lam i).ord)
    ⟨0,Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans_le (regular i).aleph0_le)⟩
  obtain ⟨S,size,win⟩ := families (I := τ.ord.ToType) (L := fun i => (lam i).ord.ToType)
    X A (fun z => availableOfProjected (data z)) guess
    (boundOfRegular reg ((mk_ord_toType τ).trans_lt small))
    (by rw [mk_ord_toType]; exact reg.aleph0_le)
    (by simp only [mk_ord_toType]; exact small.le)
    (by rw [mk_ord_toType]; exact few)
    (fun i => by simp only [mk_ord_toType]; exact (large i).le) room zero
  exact ⟨S,fun i => (size i).trans_eq (mk_ord_toType _),win⟩

end Erdos601.Schedule
#print axioms Erdos601.Schedule.regularFamilies
