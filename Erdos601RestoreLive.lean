module
public import Erdos601LiveBatches
public import Erdos601RequestClosure

@[expose] public section


namespace Erdos601.Schedule
open Set Cardinal Ordinal ScalarFusion Expansion
open scoped Cardinal Ordinal
universe u
variable {I V : Type u} [LinearOrder I] {L : I → Type u}

def Safe (G : SimpleGraph V) (S : ∀ i, Set (I → L i)) (q : Rows L)
    (A : Parts L V) (j : I) : Set V :=
  {y | ∀ i s, Alive S q j i s → s j = q i j → ∀ x ∈ A i s, Avoid G x y}

variable [LinearOrder V] [WellFoundedLT V]
abbrev Space (lam : I → Cardinal.{u}) := fun i => Ix (lam i)

theorem restoreLive {κ : Cardinal.{u}} (unc : ℵ₀ < κ)
    (p : V → List V) (last : ∀ x, (p x).getLast? = some x)
    (lam : I → Cardinal.{u}) (reg : ∀ i, (lam i).IsRegular)
    (S : ∀ i, Set (I → Ix (lam i))) (q : Rows (Space lam)) (A : Parts (Space lam) V)
    (j : I) (short : #(Iio j) < κ.ord.cof)
    (birth : ∀ i < j, Birth (pathComparability p) S q A i)
    (size : ∀ i < j, #(⋃ s ∈ S i, A i s) < κ)
    (Y : Set (Set V)) (req : ∀ R ∈ Y, Request κ R)
    (active : I → Set (Set V)) (few : ∀ i < j, #(active i) < lam i)
    (past : ∀ R ∈ Y, ∀ i s, Alive S q j i s → R ∉ active i →
      ∀ x ∈ A i s, ∀ y ∈ R, Avoid (pathComparability p) x y) :
    ∃ b : ∀ i, Ix (lam i), ∀ r : Rows (Space lam),
      (∀ i k, i < k → k < j → q i k = r i k) → (∀ i, i < j → b i < r i j) →
      ∀ R ∈ Y, Meets (Safe (pathComparability p) S r A j) R := by
  classical
  let U := Live S q A j
  obtain ⟨anti,unique⟩ := liveInvariant birth
  let label (a : U) := (unique a.val a.property).exists.choose
  have info (a : U) : Alive S q j (label a).1 (label a).2 ∧ a.val ∈ A (label a).1 (label a).2 :=
    (unique a.val a.property).exists.choose_spec
  let active' (i : I) := {R : Y | i < j ∧ R.val ∈ active i}
  have small (i : I) : #(active' i) < lam i := by
    by_cases lt : i < j
    · let f : active' i → active i := fun r => ⟨r.val.val,r.property.2⟩
      have inj : Function.Injective f := fun _ _ eq =>
        Subtype.ext (Subtype.ext (congrArg (fun u : active i => u.val) eq))
      exact (Cardinal.mk_le_of_injective inj).trans_lt (few i lt)
    · have empty : active' i = ∅ := eq_empty_iff_forall_notMem.mpr (fun _ h => lt h.1)
      simpa [empty] using (reg i).pos
  let γ (R : Y) := (req R.val R.property).2.choose
  have full (R : Y) : inheritedType R.val = ω ^ γ R := (req R.val R.property).2.choose_spec
  obtain ⟨b,hb⟩ := ForestRestore.stage unc p last U (liveSmall unc.le short size)
    anti Subtype.val γ full (fun R => (req R.val R.property).1) active' lam reg small
    (fun a => (label a).1) (fun a => (label a).2 j) (by
      intro R a h x
      exact past R.val R.property _ _ (info a).1
        (fun mem => h ⟨(info a).1.1,mem⟩) _ (info a).2 _ x.property)
  refine ⟨b,fun r same high R hr => ?_⟩
  let : ∀ i, NoMaxOrder (Ix (lam i)) := fun i => Cardinal.noMaxOrder (reg i).aleph0_le
  choose upper hu using fun i => exists_gt (b i)
  let v : ∀ i, Ix (lam i) := fun i => if i < j then r i j else upper i
  have win (i : I) : b i < v i := by
    unfold v
    split
    · next lt => exact high i lt
    · exact hu i
  let D := ForestRestore.residual p U (L := Space lam)
    (fun a => (label a).1) (fun a => (label a).2 j) v R
  have eq : inheritedType D = inheritedType R :=
    (hb v win ⟨R,hr⟩).trans (full ⟨R,hr⟩).symm
  unfold Meets
  refine le_antisymm (Ordinal.type_mono inter_subset_right) ?_
  rw [← eq,← liftSubset R D]
  apply Ordinal.type_mono
  rintro _ ⟨y,hy,rfl⟩
  refine ⟨?_,y.property⟩
  intro i s alive test x hx
  have old : Alive S q j i s := ⟨alive.1,alive.2.1,
    fun k h klt => (alive.2.2 k h klt).trans (same i k h klt).symm⟩
  let a : U := ⟨x,i,s,old,hx⟩
  have tag : label a = ⟨i,s⟩ :=
    (unique a.val a.property).unique (info a) ⟨old,hx⟩
  apply hy a
  change (label a).2 j = v (label a).1
  rw [tag]
  exact test.trans (ite_eq_left alive.1).symm

end Erdos601.Schedule
#print axioms Erdos601.Schedule.restoreLive
