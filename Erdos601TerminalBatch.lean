module
public import Erdos601ParallelAntichains
public import Erdos601ClosedCut

@[expose] public section


namespace Erdos601.Schedule
open Set Cardinal Ordinal
open scoped Cardinal
universe u

/-- Every schedule receives an entire cardinal-sized selection in every
terminal. All schedule parts together are a single injective antichain. -/
theorem terminalBatch {χ : Cardinal.{u}} (reg : χ.IsRegular) (unc : ℵ₀ < χ)
    {J S V : Type u} (few : #J < χ) (width : #S < χ)
    (p : V → List V) (last : ∀ x, (p x).getLast? = some x)
    (R : J → Set V) (apart : Pairwise fun i j => Disjoint (R i) (R j))
    (room : ∀ j, χ ≤ #(R j)) :
    ∃ v : (J × S) × Ix χ → V, Function.Injective v ∧
      (∀ a, v a ∈ R a.1.1) ∧ GraphIndependent (pathComparability p) (range v) := by
  classical
  have pools (j : J) : Nonempty ((S × Ix χ) ↪ R j) := by
    apply (Cardinal.le_def _ _).mp
    simp only [mk_prod, Cardinal.lift_id, Ix, mk_ord_toType]
    exact ((mul_le_mul' width.le le_rfl).trans (Cardinal.mul_eq_self unc.le).le).trans (room j)
  let e (j : J) := (pools j).some
  let W := (J × S) ×ₗ Ix χ
  let send (x : W) := (e (ofLex x).1.1 ((ofLex x).1.2,(ofLex x).2)).val
  have inj : Function.Injective send := by
    intro x y same
    obtain ⟨⟨j,s⟩,a⟩ := x
    obtain ⟨⟨k,t⟩,b⟩ := y
    change (e j (s,a)).val = (e k (t,b)).val at same
    have eq : j = k := by
      by_contra ne
      exact Set.disjoint_left.mp (apart ne) (e j (s,a)).property
        (same.symm ▸ (e k (t,b)).property)
    subst k
    have pair := (e j).injective (Subtype.ext same)
    cases pair
    rfl
  have pinj : Function.Injective p := fun x y eq =>
    Option.some.inj ((last x).symm.trans (eq ▸ last y))
  let anc (x y : W) := PathAncestor p (send x) (send y)
  let depth (x : W) := (p (send x)).length
  have cf : ℵ₀ < χ.ord.cof := by rw [reg.cof_ord]; exact unc
  obtain ⟨A,anti,_,finite⟩ := ParallelAntichains.parallel_antichains cf
    (mk_ord_toType χ).le anc depth (fun _ _ h => PathAncestor.length_lt pinj h)
    (fun _ _ _ h k eq => inj (PathAncestor.unique_at_length pinj eq h k))
  let bad (j : J × S) := {i : Ix χ | #({x : Ix χ | toLex (j,x) ∈ A i} : Set (Ix χ)) < χ}
  have short : #(J × S) < χ := by
    simp only [mk_prod,Cardinal.lift_id]
    exact Cardinal.mul_lt_of_lt unc.le few width
  have tiny : #(⋃ j, bad j) < χ :=
    (Cardinal.card_iUnion_lt_iff_forall_of_isRegular reg short).mpr
      (fun j => (Cardinal.lt_aleph0_iff_set_finite.mpr (finite j)).trans unc)
  obtain ⟨i,good⟩ : ∃ i, i ∉ ⋃ j, bad j := by
    by_contra! h
    have eq := eq_univ_of_forall h
    rw [eq,Cardinal.mk_univ,mk_ord_toType] at tiny
    exact lt_irrefl _ tiny
  have many (j : J × S) : Nonempty (Ix χ ↪ {x : Ix χ | toLex (j,x) ∈ A i}) := by
    apply (Cardinal.le_def _ _).mp
    rw [mk_ord_toType]
    exact le_of_not_gt (fun lt => good (mem_iUnion.mpr ⟨j,lt⟩))
  let f (j : J × S) := (many j).some
  let g (a : (J × S) × Ix χ) : W := toLex (a.1,(f a.1 a.2).val)
  have inside (a : (J × S) × Ix χ) : g a ∈ A i := (f a.1 a.2).property
  refine ⟨send ∘ g,inj.comp ?_,fun a => (e a.1.1 _).property,?_⟩
  · rintro ⟨j,x⟩ ⟨k,y⟩ h
    have eq := congrArg ofLex h
    change (j,(f j x).val) = (k,(f k y).val) at eq
    have jk : j = k := congrArg Prod.fst eq
    subst k
    exact Prod.ext rfl ((f j).injective (Subtype.ext (congrArg Prod.snd eq)))
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ (h | h)
    · exact anti i _ (inside a) _ (inside b) h
    · exact anti i _ (inside b) _ (inside a) h

end Erdos601.Schedule
#print axioms Erdos601.Schedule.terminalBatch
