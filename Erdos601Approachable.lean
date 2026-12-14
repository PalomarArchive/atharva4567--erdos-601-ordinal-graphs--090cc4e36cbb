module
public import Erdos601ClosedCut

@[expose] public section


namespace Erdos601.Schedule
open Set Cardinal Ordinal ScalarFusion
open scoped Cardinal
universe u

theorem Cut.above {D : Type u} [LinearOrder D] {c : Cardinal.{u}} {d : D}
    (h : Cut c d) (inf : ℵ₀ ≤ c) (x : D) (lt : x < d) : ∃ b < d, x < b := by
  obtain ⟨b,hb,high⟩ := h.room (ULift.{u} Unit)
    (by simpa using Cardinal.one_lt_aleph0.trans_le inf) (fun _ => x) (fun _ => lt)
  exact ⟨b,hb,high ⟨()⟩⟩

/-- An enumeration gives small initial sets. The cut is chosen after
the closure function, while all prefixes come from the same enumeration. -/
theorem approachable {τ μ Λ : Cardinal.{u}} (reg : τ.IsRegular)
    (mid : μ.IsRegular) (large : Λ.IsRegular) (gap : τ < μ) (high : μ < Λ)
    (prev : ∀ a < μ, a ≤ τ)
    (code : Ix Λ → Ix Λ → Ix μ)
    (inj : ∀ v, InjOn (code v) (Iio v))
    (b : Ix Λ → Ix μ → Ix Λ)
    (X : Ix Λ → Set (Ix Λ))
    (list : ∀ v i, X (b v i) = {x | x < v ∧ code v x < i})
    (F : Ix Λ → Ix Λ) :
    ∃ d : Ix Λ, ClosedAt F d ∧ ∃ A, Projected τ X A d ∧ #A ≤ τ := by
  classical
  let U (v : Ix Λ) (a : Ix μ) := {x | x < v ∧ code v x < a}
  have small (v : Ix Λ) (a : Ix μ) : #(U v a) < μ := by
    let e : U v a → Iio a := fun x => ⟨code v x.val,x.property.2⟩
    have hi : Function.Injective e := fun x y eq =>
      Subtype.ext (inj v x.property.1 y.property.1 (congrArg Subtype.val eq))
    exact (Cardinal.mk_le_of_injective hi).trans_lt (shortIndex a)
  have bounds (v : Ix Λ) : ∃ t : Ix Λ, v ≤ t ∧ (∀ x < v, F x ≤ t) ∧ ∀ i, b v i ≤ t := by
    obtain ⟨q,hq⟩ := boundOfRegular large (shortIndex v) (fun x : Iio v => F x.val)
    obtain ⟨r,hr⟩ := boundOfRegular large ((mk_ord_toType μ).trans_lt high) (b v)
    exact ⟨max v (max q r),le_max_left _ _,fun x hx =>
      ((hq ⟨x,hx⟩).trans (le_max_left _ _)).trans (le_max_right _ _),fun i =>
      ((hr i).trans (le_max_right _ _)).trans (le_max_right _ _)⟩
  choose H hH using bounds
  obtain ⟨β,cut,closed⟩ := closedCut mid large high (fun x _ => H x)
  have advance (a : Ix μ) : ∃ w < β, ∀ x ∈ U β a, H x < w := by
    obtain ⟨w,hw,up⟩ := cut.room (U β a) (small β a) (fun x => H x.val)
      (fun x => closed x.val x.property.1 x.val x.property.1)
    exact ⟨w,hw,fun x hx => up ⟨x,hx⟩⟩
  choose w hw using advance
  have coherence (a : Ix μ) : ∃ r : Ix μ, code β (w a) ≤ r ∧
      (∀ v ∈ U β a, ∀ x ∈ U β a, code v x ≤ r) ∧
      ∀ v ∈ U β a, ∀ x ∈ U v a, code β x ≤ r := by
    obtain ⟨q,hq⟩ := boundPair mid (small β a) (small β a)
      (fun v x => code v.val x.val)
    choose s hs using fun v : U β a => boundOfRegular mid (small v.val a)
      (fun x => code β x.val)
    obtain ⟨t,ht⟩ := boundOfRegular mid (small β a) s
    refine ⟨max (code β (w a)) (max q t),le_max_left _ _,?_,?_⟩
    · intro v hv x hx
      exact ((hq ⟨v,hv⟩ ⟨x,hx⟩).trans (le_max_left _ _)).trans (le_max_right _ _)
    · intro v hv x hx
      exact (((hs ⟨v,hv⟩ ⟨x,hx⟩).trans (ht ⟨v,hv⟩)).trans
        (le_max_right _ _)).trans (le_max_right _ _)
  choose r hr using coherence
  obtain ⟨i,ci,cl⟩ := closedCut reg mid gap (fun a _ => r a)
  have advanceI (a : Ix μ) (ha : a < i) : w a ∈ U β i :=
    ⟨(hw a).1,(hr a).1.trans_lt (cl a ha a ha)⟩
  have step (x : Ix Λ) (hx : x ∈ U β i) : ∃ y ∈ U β i, H x < y := by
    obtain ⟨a,ha,gt⟩ := ci.above reg.aleph0_le _ hx.2
    exact ⟨w a,advanceI a ha,(hw a).2 x ⟨hx.1,gt⟩⟩
  let T := {z : Ix Λ | ∀ x ∈ U β i, x ≤ z}
  have ne : T.Nonempty := ⟨β,fun _ hx => hx.1.le⟩
  let d := wellFounded_lt.min T ne
  have top : d ∈ T := wellFounded_lt.min_mem T ne
  have less (x : Ix Λ) (hx : x ∈ U β i) : H x < d := by
    obtain ⟨y,hy,lt⟩ := step x hx
    exact lt.trans_le (top y hy)
  have unb (y : Ix Λ) (hy : y < d) : ∃ x ∈ U β i, y < x := by
    by_contra! bad
    exact wellFounded_lt.not_lt_min T (show y ∈ T from bad) hy
  refine ⟨d,?_,U β i,⟨fun x hx => (hH x).1.trans_lt (less x hx),unb,?_,?_⟩,
    prev _ (small β i)⟩
  · intro y hy
    obtain ⟨x,hx,gt⟩ := unb y hy
    exact ((hH x).2.1 y gt).trans_lt (less x hx)
  · rw [Ordinal.cof_type,Order.le_cof_iff]
    intro S cofinal
    by_contra! short
    obtain ⟨a,ha,up⟩ := ci.room S short (fun x => code β x.val.val)
      (fun x => x.val.property.2)
    obtain ⟨x,hx,le⟩ := cofinal ⟨w a,advanceI a ha⟩
    have gt := (hw a).2 x.val ⟨x.property.1,up ⟨x,hx⟩⟩
    exact (lt_of_le_of_lt (hH x.val).1 gt).not_ge le
  · intro v hv
    refine ⟨b v i,((hH v).2.2 i).trans_lt (less v hv),?_⟩
    rw [list]
    ext x
    constructor
    · rintro ⟨lt,hx⟩
      obtain ⟨a,ha,gt⟩ := ci.above reg.aleph0_le _ (max_lt hv.2 hx)
      have bound := (hr a).2.2 v ⟨hv.1,(le_max_left _ _).trans_lt gt⟩
        x ⟨lt,(le_max_right _ _).trans_lt gt⟩
      exact ⟨⟨lt.trans hv.1,bound.trans_lt (cl a ha a ha)⟩,lt⟩
    · rintro ⟨hx,lt⟩
      obtain ⟨a,ha,gt⟩ := ci.above reg.aleph0_le _ (max_lt hv.2 hx.2)
      have bound := (hr a).2.1 v ⟨hv.1,(le_max_left _ _).trans_lt gt⟩
        x ⟨hx.1,(le_max_right _ _).trans_lt gt⟩
      exact ⟨lt,bound.trans_lt (cl a ha a ha)⟩

end Erdos601.Schedule
#print axioms Erdos601.Schedule.approachable
