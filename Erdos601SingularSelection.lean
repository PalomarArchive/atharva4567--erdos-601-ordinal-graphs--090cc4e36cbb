module
public import Erdos601FusionStep

@[expose] public section


namespace Erdos601.Schedule
open Set Cardinal Ordinal Expansion ScalarFusion
open scoped Cardinal Ordinal
universe u
variable {V : Type u} {κ : Cardinal.{u}}

theorem budgets (sing : κ.IsSingular) (roots : Set (Set V)) (few : #roots < κ) :
    ∃ m lam χ : Ix κ.ord.cof → Cardinal.{u}, Budget κ roots m lam χ ∧
      ∀ i, Order.succ (Order.succ κ.ord.cof) < lam i := by
  let τ := κ.ord.cof
  have reg : τ.IsRegular := Cardinal.isRegular_cof (Cardinal.isSuccLimit_ord sing.aleph0_le)
  let : NoMaxOrder (Ix τ) := Cardinal.noMaxOrder reg.aleph0_le
  obtain ⟨U,cof,ty⟩ := Ordinal.exists_ord_cof_eq κ.ord.ToType
  rw [Ordinal.cof_toType] at ty
  let e : Ix τ ≃o U := OrderIso.ofRelIsoLT
    (Ordinal.type_eq.mp ((Ordinal.type_toType τ.ord).trans ty.symm)).some
  let w (i : Ix τ) := ((e i).val : Ordinal).card
  have wm : Monotone w := fun i j le =>
    Ordinal.card_le_card (Ordinal.ToType.mk.symm.monotone (e.monotone le))
  have sup (a : Cardinal.{u}) (lt : a < κ) : ∃ i, a ≤ w i := by
    let x : Ix κ := Ordinal.ToType.mk ⟨a.ord,Cardinal.ord_lt_ord.mpr lt⟩
    obtain ⟨z,hz,le⟩ := cof x
    refine ⟨e.symm ⟨z,hz⟩,?_⟩
    have cmp : (x : Ordinal) ≤ (z : Ordinal) := Ordinal.ToType.mk.symm.monotone le
    apply Cardinal.ord_le.mp
    simpa [x] using cmp
  let base := Order.succ (Order.succ τ)
  let m (i : Ix τ) := max base (max #roots (w i))
  have sm (i : Ix τ) : m i < κ :=
    max_lt (sing.isSuccLimit.succ_lt (sing.isSuccLimit.succ_lt sing.cof_ord_lt))
      (max_lt few (Cardinal.lt_ord.mp (e i).val.toOrd.property))
  have basele : τ ≤ base := (Order.lt_succ τ).le.trans (Order.lt_succ _).le
  have im (i : Ix τ) : ℵ₀ ≤ m i := (reg.aleph0_le.trans basele).trans (le_max_left _ _)
  refine ⟨m,fun i => Order.succ (m i),fun i => Order.succ (Order.succ (m i)),
    ⟨shortIndex,im,fun i => ((shortIndex i).le.trans basele).trans (le_max_left _ _),
    fun i => (le_max_left _ _).trans (le_max_right _ _),
    fun _ _ h => max_le_max le_rfl (max_le_max le_rfl (wm h)),?_,
    fun i => Order.lt_succ _,fun i => Order.lt_succ _,
    fun i => sing.isSuccLimit.succ_lt (sing.isSuccLimit.succ_lt (sm i)),
    fun i => Cardinal.isRegular_succ (im i),
    fun i => Cardinal.isRegular_succ ((im i).trans (Order.lt_succ _).le)⟩,
    fun i => (show base ≤ m i from le_max_left _ _).trans_lt (Order.lt_succ _)⟩
  intro c lt i
  obtain ⟨a,ha⟩ := sup c lt
  obtain ⟨j,hj⟩ := exists_gt (max i a)
  refine ⟨j,(le_max_left _ _).trans_lt hj,?_⟩
  exact ((ha.trans (wm ((le_max_right _ _).trans hj.le))).trans (le_max_right _ _)).trans
    (le_max_right _ _)

variable [LinearOrder V] [WellFoundedLT V]

/-- Unconditional simultaneous selection, including overlapping power requests. -/
theorem singularSelection (sing : κ.IsSingular)
    (p : V → List V) (last : ∀ x, (p x).getLast? = some x)
    (roots : Set (Set V)) (few : #roots < κ) (start : ∀ R ∈ roots, Request κ R) :
    ∃ A : Set V, GraphIndependent (pathComparability p) A ∧ ∀ R ∈ roots, Meets A R := by
  classical
  let τ := κ.ord.cof
  have reg : τ.IsRegular := Cardinal.isRegular_cof (Cardinal.isSuccLimit_ord sing.aleph0_le)
  have unc := reg.aleph0_le.trans_lt sing.cof_ord_lt
  let z : Ix τ := Ordinal.ToType.mk ⟨0,reg.ord_pos⟩
  obtain ⟨m,lam,χ,bud,large⟩ := budgets sing roots few
  obtain ⟨S,size,sync⟩ := synchronization reg lam bud.row large
  let zero (i : Ix τ) : Ix (lam i) := Ordinal.ToType.mk ⟨0,(bud.row i).ord_pos⟩
  obtain ⟨q,state,hq,h⟩ := causalPlay (State := Entry V lam) S sync zero
    (Legal κ roots m χ p S) legalLocal
    (extendLegal unc sing.not_isRegular bud start last (fun i => (size i).2))
  let A : Parts (Space lam) V := fun i => (state i).2
  let W := ⋃ i, A i (q i)
  let Y := ⋃ i, (state i).1
  have born (i : Ix τ) : Birth (pathComparability p) S q A i :=
    ⟨(h i).anti,(h i).apart,(h i).safe⟩
  refine ⟨W,finalIndependent born hq,?_⟩
  have req (R : Set V) (mem : R ∈ Y) : Request κ R := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp mem
    exact (h i).req R hi
  have closed (R : Set V) (mem : R ∈ Y) (big : κ.ord < inheritedType R)
      (low : cost R < κ) : Suffices R Y := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp mem
    obtain ⟨j,lt,cap⟩ := bud.cofinal _ low i
    intro Z hit
    exact (h j).expand R (Or.inr (mem_iUnion.mpr ⟨⟨i,lt⟩,hi⟩)) big cap Z
      (fun B hb => hit B (mem_iUnion.mpr ⟨j,hb⟩))
  have terminal (R : Set V) (mem : R ∈ Y) (_ : inheritedType R = κ.ord) :
      κ ≤ #(W ∩ R : Set V) := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp mem
    by_contra! small
    obtain ⟨j,lt,cap⟩ := bud.cofinal _ small i
    have many := (h j).many R (Or.inr (mem_iUnion.mpr ⟨⟨i,lt⟩,hi⟩)) (q j) (hq j)
    have sub : A j (q j) ∩ R ⊆ W ∩ R := fun _ hx =>
      ⟨mem_iUnion.mpr ⟨j,hx.1⟩,hx.2⟩
    exact ((bud.room j).trans (bud.width j)).not_ge
      ((many.trans (Cardinal.mk_le_mk_of_subset sub)).trans cap)
  exact fun R hr => fullOfClosure unc sing.not_isRegular Y req closed W terminal R
    (mem_iUnion.mpr ⟨z,(h z).keep (Or.inl hr)⟩)

/-- Actual ordinal graph theorem for every principal term of singular size. -/
theorem singularPower {γ : Ordinal.{u}} (sing : (ω ^ γ).card.IsSingular) :
    Partition (ω ^ γ) := by
  intro G rayless
  obtain ⟨_,p,_,hp,sub,_⟩ := exists_normal_rayless_comparability rayless
  let R := (univ : Set (ω ^ γ).ToType)
  have eq : inheritedType R = ω ^ γ :=
    OrderIso.Set.univ.ordinalType_congr.trans (Ordinal.type_toType _)
  have req : Request (ω ^ γ).card R := by
    refine ⟨?_,γ,eq⟩
    exact (Ordinal.card_type ((· < ·) : R → R → Prop)).symm.trans (congrArg Ordinal.card eq)
  have few : #({R} : Set (Set (ω ^ γ).ToType)) < (ω ^ γ).card := by
    rw [Cardinal.mk_singleton]
    exact Cardinal.one_lt_aleph0.trans_le sing.aleph0_le
  obtain ⟨A,anti,hit⟩ := singularSelection sing p (fun x => (hp x).2) {R} few
    (by rintro _ h; rw [mem_singleton_iff.mp h]; exact req)
  refine ⟨A,fun _ _ hx hy e => anti hx hy (sub e),?_⟩
  have full := (hit R (mem_singleton R)).trans eq
  rw [show A ∩ R = A from inter_univ A] at full
  exact full

end Erdos601.Schedule
#check Erdos601.Schedule.singularSelection
#print axioms Erdos601.Schedule.singularSelection
#check Erdos601.Schedule.singularPower
#print axioms Erdos601.Schedule.singularPower
