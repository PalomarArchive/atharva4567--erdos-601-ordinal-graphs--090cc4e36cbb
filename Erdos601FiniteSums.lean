module
public import Erdos601Gluing
public import Erdos601PowerExpansion
public import Mathlib.Combinatorics.SimpleGraph.Maps

@[expose] public section


namespace Erdos601.Sums
open Set Ordinal Expansion
open scoped Ordinal
universe u
variable {V : Type u} [LinearOrder V] [WellFoundedLT V]

theorem split (R : Set V) (a b : Ordinal.{u}) (eq : inheritedType R = a + b) :
    ∃ S T : Set V, S ⊆ R ∧ T ⊆ R ∧ inheritedType S = a ∧ inheritedType T = b ∧
      ∀ x ∈ S, ∀ y ∈ T, x < y := by
  let S := ordinalBlock R 0 a
  let T := ordinalBlock R a b
  refine ⟨Subtype.val '' S,Subtype.val '' T,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩; exact x.property
  · rintro _ ⟨x,_,rfl⟩; exact x.property
  · exact (liftSubset R S).trans (ordinalBlock_type 0 a (by
      rw [zero_add]; exact (show a ≤ a + b from le_self_add).trans_eq eq.symm))
  · exact (liftSubset R T).trans (ordinalBlock_type a b eq.ge)
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have lt := hx.2
    rw [zero_add] at lt
    exact (Ordinal.typein_lt_typein (α := R) LT.lt).mp (lt.trans_le hy.1)

theorem lower {S T U : Set V} (hs : S ⊆ U) (ht : T ⊆ U)
    (sep : ∀ x ∈ S, ∀ y ∈ T, x < y) :
    inheritedType S + inheritedType T ≤ inheritedType U := by
  rw [inheritedType,inheritedType,← Ordinal.type_sum_lex]
  let f : S ⊕ T → U := Sum.elim (fun x => ⟨x,hs x.property⟩) (fun y => ⟨y,ht y.property⟩)
  apply (RelEmbedding.ofMonotone f ?_).ordinal_type_le
  intro a b h
  cases h with
  | inl h => exact h
  | inr h => exact h
  | sep x y => exact sep x x.property y y.property

/-- Finite decomposition paying attention to inherited, rather than ambient, order. -/
theorem pieces (a : Ordinal.{u}) (lim : Order.IsSuccLimit a)
    (R : Set V) (eq : inheritedType R = a) :
    ∃ F : Finset (Set V),
      (∀ S ∈ F, S ⊆ R ∧ ∃ γ : Ordinal.{u}, 0 < γ ∧ inheritedType S = ω ^ γ) ∧
      ∀ A, (∀ S ∈ F, Meets A S) → Meets A R := by
  classical
  induction a using (wellFounded_lt (α := Ordinal.{u})).induction generalizing R with
  | h a ih =>
    let γ := Ordinal.log ω a
    have pos : 0 < γ := Ordinal.log_pos Ordinal.one_lt_omega0 lim.ne_bot
      (Ordinal.omega0_le_of_isSuccLimit lim)
    have le : ω ^ γ ≤ a := Ordinal.opow_log_le_self ω lim.ne_bot
    rcases le.eq_or_lt with same | lt
    · refine ⟨{R},?_,fun A hit => hit R (Finset.mem_singleton_self _)⟩
      intro S h
      rw [Finset.mem_singleton.mp h]
      exact ⟨subset_rfl,γ,pos,eq.trans same.symm⟩
    let b := a - ω ^ γ
    have sum : ω ^ γ + b = a := Ordinal.add_sub_cancel_of_le le
    obtain ⟨S,T,hs,ht,es,et,sep⟩ := split R _ _ (eq.trans sum.symm)
    obtain ⟨F,good,finish⟩ := ih b (Ordinal.sub_omega0_opow_log_lt lim.ne_bot)
      (Ordinal.isSuccLimit_sub lim.isSuccPrelimit lt) T et
    refine ⟨insert S F,?_,?_⟩
    · intro X hx
      rcases Finset.mem_insert.mp hx with rfl | old
      · exact ⟨hs,γ,pos,es⟩
      · exact ⟨(good X old).1.trans ht,(good X old).2⟩
    · intro A hit
      have s : inheritedType (A ∩ S) = ω ^ γ :=
        (hit S (Finset.mem_insert_self _ _)).trans es
      have t : inheritedType (A ∩ T) = b :=
        (finish A (fun X h => hit X (Finset.mem_insert_of_mem h))).trans et
      unfold Meets
      refine le_antisymm (Ordinal.type_mono inter_subset_right) ?_
      rw [eq,← sum,← s,← t]
      exact lower (inter_subset_inter_right A hs) (inter_subset_inter_right A ht)
        (fun x hx y hy => sep x hx.2 y hy.2)

theorem selectInside {G : SimpleGraph V} (rayless : Rayless G)
    {a : Ordinal.{u}} (part : Partition a) (R : Set V) (eq : inheritedType R = a) :
    ∃ S ⊆ R, GraphIndependent G S ∧ inheritedType S = a := by
  let e : a.ToType ≃o R := OrderIso.ofRelIsoLT
    (Ordinal.type_eq.mp ((Ordinal.type_toType a).trans eq.symm)).some
  let f (x : a.ToType) := (e x).val
  have mono : StrictMono f := fun _ _ lt => e.strictMono lt
  have no : Rayless (G.comap f) := by
    rintro ⟨v,inj,h⟩
    exact rayless ⟨f ∘ v,mono.injective.comp inj,h⟩
  obtain ⟨A,ind,full⟩ := part _ no
  have sub : f '' A ⊆ R := by rintro _ ⟨x,_,rfl⟩; exact (e x).property
  refine ⟨f '' A,sub,?_,le_antisymm ((Ordinal.type_mono sub).trans_eq eq) ?_⟩
  · rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ind hx hy
  let g : A → (f '' A : Set V) := fun x => ⟨f x,x,x.property,rfl⟩
  have strict : StrictMono g := fun _ _ lt => mono lt
  exact full.ge.trans (OrderEmbedding.ofStrictMono g strict).ltEmbedding.ordinal_type_le

theorem partition_add {a b : Ordinal.{u}} (la : Order.IsSuccLimit a)
    (lb : Order.IsSuccLimit b) (pa : Partition a) (pb : Partition b) : Partition (a + b) := by
  classical
  intro G rayless
  obtain ⟨_,p,_,hp,sub,no⟩ := exists_normal_rayless_comparability rayless
  have inj : Function.Injective p := fun x y eq =>
    Option.some.inj ((hp x).2.symm.trans (eq ▸ (hp y).2))
  let W := (univ : Set (a + b).ToType)
  have eq : inheritedType W = a + b :=
    OrderIso.Set.univ.ordinalType_congr.trans (Ordinal.type_toType _)
  obtain ⟨S,T,_,_,es,et,sep⟩ := split W a b eq
  obtain ⟨X,hx,ix,ex⟩ := selectInside no pa S es
  obtain ⟨Y,hy,iy,ey⟩ := selectInside no pb T et
  obtain ⟨F,hF,endF⟩ := pieces a la X ex
  obtain ⟨H,hH,endH⟩ := pieces b lb Y ey
  let K := F ∪ H
  let e := Fintype.equivFin (↥K)
  let B (i : Fin (Fintype.card (↥K))) := (e.symm i).val
  have data (i) : GraphIndependent (pathComparability p) (B i) ∧
      ∃ γ : Ordinal.{u}, 0 < γ ∧ inheritedType (B i) = ω ^ γ := by
    rcases Finset.mem_union.mp (e.symm i).property with h | h
    · obtain ⟨le,good⟩ := hF _ h
      exact ⟨fun _ _ u v => ix (le u) (le v),good⟩
    · obtain ⟨le,good⟩ := hH _ h
      exact ⟨fun _ _ u v => iy (le u) (le v),good⟩
  choose γ pos types using fun i => (data i).2
  obtain ⟨A,_,ind,hit⟩ := glue_finite_power_antichains p inj _ γ pos B types
    (fun i => (data i).1)
  have all (Z) (hz : Z ∈ K) : Meets A Z := by
    let i := e ⟨Z,hz⟩
    have h : Meets A (B i) := (hit i).trans (types i).symm
    simpa only [B,i,Equiv.symm_apply_apply] using h
  have left := endF A (fun Z h => all Z (Finset.mem_union_left _ h))
  have right := endH A (fun Z h => all Z (Finset.mem_union_right _ h))
  refine ⟨A,fun _ _ u v h => ind u v (sub h),le_antisymm
    ((Ordinal.type_mono (subset_univ A)).trans_eq eq) ?_⟩
  have low : inheritedType (A ∩ X) + inheritedType (A ∩ Y) ≤ inheritedType A :=
    lower inter_subset_left inter_subset_left (fun x h y k => sep x (hx h.2) y (hy k.2))
  exact (congrArg₂ (· + ·) (left.trans ex) (right.trans ey)).ge.trans low

end Erdos601.Sums
#print axioms Erdos601.Sums.partition_add
