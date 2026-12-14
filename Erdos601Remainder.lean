module
public import Erdos601Graph
public import Mathlib.SetTheory.Ordinal.Arithmetic

@[expose] public section


namespace Erdos601
open Set Ordinal
universe u

/-- Any upward closed embedded tail inherits the graph partition relation. -/
theorem partition_tail {a b : Ordinal.{u}} (part : Partition a)
    (e : b.ToType ↪o a.ToType)
    (tail : ∀ i x, e i ≤ x → ∃ j, e j = x) : Partition b := by
  classical
  intro G rayless
  let H : SimpleGraph a.ToType :=
    { Adj := fun x y => ∃ i j, e i = x ∧ e j = y ∧ G.Adj i j
      symm := by
        constructor
        rintro x y ⟨i,j,h,k,edge⟩
        exact ⟨j,i,k,h,edge.symm⟩
      loopless := by
        constructor
        rintro x ⟨i,j,h,k,edge⟩
        exact edge.ne (e.injective (h.trans k.symm)) }
  have no : Rayless H := by
    rintro ⟨v,inj,step⟩
    have inside (n : ℕ) : ∃ i, e i = v n := by
      obtain ⟨i,_,eq,_,_⟩ := step n
      exact ⟨i,eq⟩
    choose w hw using inside
    apply rayless
    refine ⟨w,fun i j eq => inj ((hw i).symm.trans ((congrArg e eq).trans (hw j))),?_⟩
    intro n
    obtain ⟨i,j,h,k,edge⟩ := step n
    rwa [e.injective ((hw n).trans h.symm),e.injective ((hw (n+1)).trans k.symm)]
  obtain ⟨A,ind,full⟩ := part H no
  let f : a.ToType ≃o A := OrderIso.ofRelIsoLT
    (Ordinal.type_eq.mp ((Ordinal.type_toType a).trans full.symm)).some
  have mono : StrictMono (fun x => (f x).val) := fun _ _ h => f.strictMono h
  choose g hg using fun i => tail i (f (e i)).val (mono.le_apply (x := e i))
  have gm : StrictMono g := by
    intro i j lt
    rw [← e.lt_iff_lt, hg, hg]
    exact mono (e.strictMono lt)
  refine ⟨range g,?_,le_antisymm ?_ ?_⟩
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ edge
    exact ind (f (e i)).property (f (e j)).property ⟨_,_,hg i,hg j,edge⟩
  · exact (OrderEmbedding.subtype _).ltEmbedding.ordinal_type_le.trans_eq (Ordinal.type_toType b)
  · let h : b.ToType → range g := fun i => ⟨g i,mem_range_self i⟩
    have hm : StrictMono h := fun _ _ lt => gm lt
    exact (Ordinal.type_toType b).symm.le.trans
      (OrderEmbedding.ofStrictMono h hm).ltEmbedding.ordinal_type_le

theorem partition_remainder {a b : Ordinal.{u}} (h : Partition (a + b)) : Partition b := by
  let e (x : b.ToType) := Ordinal.ToType.mk (o := a + b)
    ⟨a + (x : Ordinal),(add_lt_add_iff_left a).mpr x.toOrd.property⟩
  have val (x : b.ToType) : (e x : Ordinal) = a + (x : Ordinal) := by simp [e]
  have mono : StrictMono e := by
    intro x y lt
    apply Ordinal.ToType.mk.symm.lt_iff_lt.mp
    change (e x : Ordinal) < (e y : Ordinal)
    rw [val,val]
    exact (add_lt_add_iff_left a).mpr (Ordinal.ToType.mk.symm.strictMono lt)
  apply partition_tail h (OrderEmbedding.ofStrictMono e mono)
  intro i x le
  have low : a ≤ (x : Ordinal) := by
    have cmp : (e i : Ordinal) ≤ (x : Ordinal) := Ordinal.ToType.mk.symm.monotone le
    rw [val] at cmp
    exact le_self_add.trans cmp
  let j := Ordinal.ToType.mk (o := b)
    ⟨(x : Ordinal) - a,(Ordinal.sub_lt_of_le low).mpr x.toOrd.property⟩
  refine ⟨j,Ordinal.ToType.mk.symm.injective (Subtype.ext ?_)⟩
  change (e j : Ordinal) = (x : Ordinal)
  rw [val]
  simpa [j] using Ordinal.add_sub_cancel_of_le low

end Erdos601
#print axioms Erdos601.partition_remainder
