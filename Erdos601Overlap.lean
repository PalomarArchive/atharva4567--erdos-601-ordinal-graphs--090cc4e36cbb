module
public import Erdos601TerminalBatch

@[expose] public section


namespace Erdos601.Schedule
open Set Cardinal
open scoped Cardinal
universe u

/-- Inject the requests into a common time line. Each vertex is reserved
only once, even for identical input pools. -/
theorem freshAllocation {χ : Cardinal.{u}} (inf : ℵ₀ ≤ χ)
    {J V : Type u} (few : #J ≤ χ) (R : J → Set V) (room : ∀ j, χ ≤ #(R j)) :
    ∃ P : J → Set V, (∀ j, P j ⊆ R j) ∧ (∀ j, χ ≤ #(P j)) ∧
      Pairwise fun i j => Disjoint (P i) (P j) := by
  classical
  have cap : #(J × Ix χ) ≤ #(Ix χ) := by
    simp only [Cardinal.mk_prod,Cardinal.lift_id,Ix,Cardinal.mk_ord_toType]
    exact (mul_le_mul' few le_rfl).trans (Cardinal.mul_eq_self inf).le
  obtain ⟨t⟩ := (Cardinal.le_def _ _).mp cap
  let rel (x y : J × Ix χ) := t x < t y
  have wf : WellFounded rel := InvImage.wf t wellFounded_lt
  have step (y : J × Ix χ) (old : ∀ x, rel x y → V) :
      ∃ v ∈ R y.1, ∀ x hx, old x hx ≠ v := by
    let E := {x | rel x y}
    let f : E → Iio (t y) := fun x => ⟨t x.val,x.property⟩
    have inj : Function.Injective f := fun _ _ eq =>
      Subtype.ext (t.injective (congrArg Subtype.val eq))
    have short := (Cardinal.mk_le_of_injective inj).trans_lt (shortIndex (t y))
    by_contra! bad
    have sub : R y.1 ⊆ range (fun x : E => old x.val x.property) := by
      intro v hv
      obtain ⟨x,hx,h⟩ := bad v hv
      exact ⟨⟨x,hx⟩,h⟩
    exact ((Cardinal.mk_le_mk_of_subset sub).trans_lt
      (Cardinal.mk_range_le.trans_lt short)).not_ge (room y.1)
  choose pick hp using step
  let g : J × Ix χ → V := wf.fix pick
  have spec (y : J × Ix χ) : g y ∈ R y.1 ∧ ∀ x, rel x y → g x ≠ g y := by
    have eq : g y = pick y (fun x _ => g x) := wf.fix_eq pick y
    rw [eq]
    exact hp y (fun x _ => g x)
  have inj : Function.Injective g := by
    intro x y eq
    rcases lt_trichotomy (t x) (t y) with lt | same | gt
    · exact ((spec y).2 x lt eq).elim
    · exact t.injective same
    · exact ((spec x).2 y gt eq.symm).elim
  refine ⟨fun j => range (fun a => g (j,a)),?_,?_,?_⟩
  · rintro j _ ⟨a,rfl⟩
    exact (spec (j,a)).1
  · intro j
    rw [Cardinal.mk_range_eq _ (fun a b eq => congrArg Prod.snd (inj eq)),mk_ord_toType]
  · intro i j ne
    apply disjoint_left.mpr
    rintro _ ⟨a,rfl⟩ ⟨b,eq⟩
    exact ne (congrArg Prod.fst (inj eq.symm))

theorem overlapBatch {χ : Cardinal.{u}} (reg : χ.IsRegular) (unc : ℵ₀ < χ)
    {J S V : Type u} (few : #J < χ) (width : #S < χ)
    (p : V → List V) (last : ∀ x, (p x).getLast? = some x)
    (R : J → Set V) (room : ∀ j, χ ≤ #(R j)) :
    ∃ v : (J × S) × Ix χ → V, Function.Injective v ∧
      (∀ a, v a ∈ R a.1.1) ∧ GraphIndependent (pathComparability p) (range v) := by
  obtain ⟨P,sub,size,apart⟩ := freshAllocation unc.le few.le R room
  obtain ⟨v,inj,inside,anti⟩ := terminalBatch reg unc few width p last P apart size
  exact ⟨v,inj,fun a => sub _ (inside a),anti⟩

end Erdos601.Schedule
#print axioms Erdos601.Schedule.overlapBatch
