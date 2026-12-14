module
public import Erdos601WordCompression

@[expose] public section

namespace Erdos601.Words
open Set Cardinal Ordinal
open scoped Cardinal Ordinal
universe u
variable {κ : Cardinal.{u}} {J V : Type u}

theorem to_partition {b : Ordinal.{u}} (reg : κ.IsRegular) (unc : ℵ₀ < κ)
    (size : b.card ≤ κ) (test : Test κ b) : Partition (κ.ord * b) := by
  classical
  intro G ray
  let e := blocks κ b
  let X := b.ToType ×ₗ K κ
  have rh : Rayless (G.comap e) := by
    rintro ⟨f,h,g⟩
    exact ray ⟨e ∘ f,e.injective.comp h,g⟩
  obtain ⟨_,p,_,paths,edges,no⟩ := exists_normal_rayless_comparability rh
  have inj : Function.Injective p := by
    intro x y eq
    exact Option.some.inj ((paths x).2.symm.trans (eq ▸ (paths y).2))
  let A (i : b.ToType) : Set X := {x | (ofLex x).1 = i}
  have big (i) : κ ≤ #(A i) := by
    let f : K κ → A i := fun a => ⟨toLex (i,a),rfl⟩
    exact (mk_ord_toType κ).ge.trans (mk_le_of_injective (f := f)
      (fun _ _ eq => congrArg (fun x : A i => (ofLex x.val).2) eq))
  obtain ⟨w,v,iw,block,distinct,cmp⟩ := compress reg unc
    ((mk_toType b).le.trans size) A big p inj no
  obtain ⟨S,full,miss⟩ := test w iw
  choose c avoid using fun i : S => miss i.val i.property
  let B (i : S) := range (fun a => (ofLex (v i.val (c i) a)).2)
  have back (i : S) (a : B i) : ∃ t, toLex (i.val,a.val) = v i.val (c i) t := by
    obtain ⟨t,eq⟩ := a.property
    exact ⟨t,ofLex.injective (Prod.ext (show (ofLex (v i.val (c i) t)).1 = i.val from block _ _ _).symm eq.symm)⟩
  have large (i : S) : κ ≤ #(B i) := by
    have unique : Function.Injective (fun a => (ofLex (v i.val (c i) a)).2) := by
      intro a b eq
      exact distinct _ _ (ofLex.injective (Prod.ext
        ((show (ofLex (v i.val (c i) a)).1 = i.val from block _ _ _).trans
        (show (ofLex (v i.val (c i) b)).1 = i.val from block _ _ _).symm) eq))
    exact (mk_ord_toType κ).ge.trans (mk_range_eq _ unique).ge
  have embeds (i : S) : Nonempty (((· < ·) : K κ → K κ → Prop) ↪r
      ((· < ·) : B i → B i → Prop)) := by
    apply Ordinal.type_le_iff'.mp
    rw [type_toType,Cardinal.ord_le,card_type]
    exact large i
  let h (i : S) := (embeds i).some
  let f (x : S ×ₗ K κ) := toLex ((ofLex x).1.val,(h (ofLex x).1 (ofLex x).2).val)
  have strict : StrictMono f := by
    intro x y xy
    rcases Prod.Lex.lt_iff.mp xy with l|⟨l,k⟩
    · exact Prod.Lex.lt_iff.mpr (.inl l)
    · refine Prod.Lex.lt_iff.mpr (.inr ⟨congrArg Subtype.val l,?_⟩)
      change (h (ofLex x).1 (ofLex x).2).val < (h (ofLex y).1 (ofLex y).2).val
      rw [l]
      exact (h (ofLex y).1).map_rel_iff.mpr k
  have good (x y) : ¬ PathAncestor p (f x) (f y) := by
    obtain ⟨a,ha⟩ := back (ofLex x).1 (h (ofLex x).1 (ofLex x).2)
    obtain ⟨t,ht⟩ := back (ofLex y).1 (h (ofLex y).1 (ofLex y).2)
    unfold f
    rw [ha,ht]
    exact fun q => avoid _ _ (ofLex y).1.property (cmp q)
  refine ⟨range (e ∘ f),?_,le_antisymm
    ((OrderEmbedding.subtype _).ltEmbedding.ordinal_type_le.trans_eq (type_toType _)) ?_⟩
  · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ edge
    exact (edges (show (G.comap e).Adj (f x) (f y) from edge)).elim (good x y) (good y x)
  · let g : S ×ₗ K κ → range (e ∘ f) := fun x => ⟨_,mem_range_self x⟩
    have mono : StrictMono g := fun _ _ l => e.strictMono (strict l)
    have bound := (OrderEmbedding.ofStrictMono g mono).ltEmbedding.ordinal_type_le
    rwa [product,full] at bound

theorem partition_iff {b : Ordinal.{u}} (reg : κ.IsRegular) (unc : ℵ₀ < κ)
    (size : b.card ≤ κ) : Partition (κ.ord * b) ↔ Test κ b :=
  ⟨of_partition (aleph0_pos.trans unc),to_partition reg unc size⟩

end Erdos601.Words
#check Erdos601.Words.partition_iff
#print axioms Erdos601.Words.partition_iff

