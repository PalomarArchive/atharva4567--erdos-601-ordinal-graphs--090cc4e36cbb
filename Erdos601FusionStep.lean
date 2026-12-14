module
public import Erdos601SafeBatch
public import Erdos601RestoreLive

@[expose] public section


namespace Erdos601.Schedule
open Set Cardinal Ordinal ScalarFusion Expansion
open scoped Cardinal Ordinal
universe u
variable {I V : Type u} [LinearOrder I] [LinearOrder V] [WellFoundedLT V]
  {κ : Cardinal.{u}} {lam : I → Cardinal.{u}}

abbrev Entry (V : Type u) (lam : I → Cardinal.{u}) (i : I) :=
  Set (Set V) × ((I → Ix (lam i)) → Set V)

def pool (roots : Set (Set V)) (j : I) (old : Past (Entry V lam) j) :=
  roots ∪ ⋃ i : Iio j, (old i.val i.property).1

structure Budget (κ : Cardinal.{u}) (roots : Set (Set V))
    (m lam χ : I → Cardinal.{u}) : Prop where
  short : ∀ i : I, #(Iio i) < κ.ord.cof
  inf : ∀ i, ℵ₀ ≤ m i
  prior : ∀ i, #(Iio i) ≤ m i
  initial : ∀ i, #roots ≤ m i
  mono : Monotone m
  cofinal : ∀ c < κ, ∀ i, ∃ j, i < j ∧ c ≤ m j
  room : ∀ i, m i < lam i
  width : ∀ i, lam i < χ i
  small : ∀ i, χ i < κ
  row : ∀ i, (lam i).IsRegular
  batch : ∀ i, (χ i).IsRegular

structure Legal (κ : Cardinal.{u}) (roots : Set (Set V)) (m χ : I → Cardinal.{u})
    (p : V → List V) (S : ∀ i, Set (I → Ix (lam i)))
    (j : I) (old : Past (Entry V lam) j) (q : Rows (Space lam)) (e : Entry V lam j) : Prop where
  keep : pool roots j old ⊆ e.1
  count : #e.1 ≤ m j
  req : ∀ R ∈ e.1, Request κ R
  expand : ∀ R ∈ pool roots j old, κ.ord < inheritedType R → cost R ≤ m j → Suffices R e.1
  fresh : ∀ R ∈ e.1, R ∉ pool roots j old → ∀ i s, ∀ h : Alive S q j i s,
    s j = q i j → ∀ x ∈ (old i h.1).2 s, ∀ y ∈ R, Avoid (pathComparability p) x y
  size : #(⋃ s ∈ S j, e.2 s) < κ
  anti : GraphIndependent (pathComparability p) (⋃ s ∈ S j, e.2 s)
  apart : ∀ s ∈ S j, ∀ t ∈ S j, s ≠ t → Disjoint (e.2 s) (e.2 t)
  safe : ∀ i s, ∀ h : Alive S q j i s, s j = q i j →
    ∀ x ∈ (old i h.1).2 s, ∀ t ∈ S j, ∀ y ∈ e.2 t, Avoid (pathComparability p) x y
  many : ∀ R ∈ pool roots j old, ∀ s ∈ S j, χ j ≤ #(e.2 s ∩ R : Set V)

variable {roots : Set (Set V)} {m χ : I → Cardinal.{u}} {p : V → List V}
    {S : ∀ i, Set (I → Ix (lam i))}

theorem legalLocal (j : I) (old : Past (Entry V lam) j) (q r : Rows (Space lam))
    (e : Entry V lam j) (same : ∀ i k, i < k → k ≤ j → q i k = r i k)
    (h : Legal κ roots m χ p S j old q e) : Legal κ roots m χ p S j old r e := by
  have back i s (a : Alive S r j i s) : Alive S q j i s :=
    ⟨a.1,a.2.1,fun k hi hk => (a.2.2 k hi hk).trans (same i k hi hk.le).symm⟩
  exact ⟨h.keep,h.count,h.req,h.expand,fun R hr new i s a eq =>
    h.fresh R hr new i s (back i s a) (eq.trans (same i j a.1 le_rfl).symm),
    h.size,h.anti,h.apart,fun i s a eq =>
    h.safe i s (back i s a) (eq.trans (same i j a.1 le_rfl).symm),h.many⟩

theorem extendLegal [WellFoundedLT I] (unc : ℵ₀ < κ) (sing : ¬κ.IsRegular)
    (bud : Budget κ roots m lam χ) (start : ∀ R ∈ roots, Request κ R)
    (last : ∀ x, (p x).getLast? = some x) (width : ∀ i, #(S i) ≤ lam i)
    (j : I) (old : Past (Entry V lam) j) (q : Rows (Space lam))
    (h : ∀ i hi, Legal κ roots m χ p S i (fun k hk => old k (hk.trans hi)) q (old i hi)) :
    ∃ b : ∀ i, Ix (lam i), ∀ r : Rows (Space lam), (∀ i k, i < k → k < j → q i k = r i k) →
      (∀ i, i < j → b i < r i j) → ∃ e, Legal κ roots m χ p S j old r e := by
  classical
  let Y := pool roots j old
  let u (i : I) : Entry V lam i := if hi : i < j then old i hi else (∅,fun _ => ∅)
  let A : Parts (Space lam) V := fun i => (u i).2
  have eq (i : I) (hi : i < j) : u i = old i hi := dite_eq_left hi
  have parts (i : I) (hi : i < j) : A i = (old i hi).2 := congrArg Prod.snd (eq i hi)
  have birth (i : I) (hi : i < j) : Birth (pathComparability p) S q A i := by
    constructor
    · rw [parts i hi]; exact (h i hi).anti
    · rw [parts i hi]; exact (h i hi).apart
    · intro k s alive test
      rw [parts k (alive.1.trans hi),parts i hi]
      exact (h i hi).safe k s alive test
  have size (i : I) (hi : i < j) : #(⋃ s ∈ S i, A i s) < κ := by
    rw [parts i hi]; exact (h i hi).size
  have few (i : I) (hi : i < j) : #(u i).1 < lam i := by
    rw [eq i hi]; exact (h i hi).count.trans_lt (bud.room i)
  have req (R : Set V) (mem : R ∈ Y) : Request κ R := by
    rcases mem with root | prior
    · exact start _ root
    obtain ⟨i,hi⟩ := mem_iUnion.mp prior
    exact (h i.val i.property).req _ hi
  have past (R : Set V) (mem : R ∈ Y) (i : I) (s : I → Ix (lam i))
      (alive : Alive S q j i s) (new : R ∉ (u i).1) :
      ∀ x ∈ A i s, ∀ y ∈ R, Avoid (pathComparability p) x y := by
    have hi := alive.1
    rw [eq i hi] at new
    have noRoot : R ∉ roots := fun hr => new ((h i hi).keep (Or.inl hr))
    let times := {k : I | k < j ∧ R ∈ (u k).1}
    have ne : times.Nonempty := by
      obtain ⟨k,hk⟩ := mem_iUnion.mp (mem.resolve_left noRoot)
      exact ⟨k.val,k.property,by rw [eq k.val k.property]; exact hk⟩
    let k := wellFounded_lt.min times ne
    have valid : k ∈ times := wellFounded_lt.min_mem times ne
    have hk := valid.1
    have here : R ∈ (old k hk).1 := by rw [← eq k hk]; exact valid.2
    have lt : i < k := by
      rcases lt_trichotomy i k with l | same | gt
      · exact l
      · subst i; exact (new here).elim
      · exact (new ((h i hi).keep (Or.inr (mem_iUnion.mpr ⟨⟨k,gt⟩,here⟩)))).elim
    have first : R ∉ pool roots k (fun a ha => old a (ha.trans hk)) := by
      rintro (root | prior)
      · exact noRoot root
      obtain ⟨a,ha⟩ := mem_iUnion.mp prior
      have early : a.val ∈ times := ⟨a.property.trans hk,by
        rw [eq _ (a.property.trans hk)]; exact ha⟩
      exact wellFounded_lt.not_lt_min times early a.property
    rw [parts i hi]
    exact (h k hk).fresh R here first i s
      ⟨lt,alive.2.1,fun a l u => alive.2.2 a l (u.trans hk)⟩ (alive.2.2 k lt hk)
  obtain ⟨b,hb⟩ := restoreLive unc p last lam bud.row S q A j (bud.short j)
    birth size Y req (fun i => (u i).1) few past
  refine ⟨b,fun r same win => ?_⟩
  have full := hb r same win
  let safe := Safe (pathComparability p) S r A j
  have count : #Y ≤ m j := by
    apply (Cardinal.mk_union_le _ _).trans
    apply Cardinal.add_le_of_le (bud.inf j) (bud.initial j)
    apply (Cardinal.mk_iUnion_le _).trans
    exact (mul_le_mul' (bud.prior j) (ciSup_le' (fun i : Iio j =>
      (h i.val i.property).count.trans (bud.mono i.property.le)))).trans
        (Cardinal.mul_eq_self (bud.inf j)).le
  obtain ⟨C,cap,inside,expand⟩ := expandStage unc sing (bud.inf j) Y count req safe full
  have big := (bud.room j).trans (bud.width j)
  obtain ⟨B,sub,small,anti,apart,many⟩ := safeBatch p last (bud.batch j)
    ((bud.inf j).trans_lt big) (bud.small j) (S j) ((width j).trans_lt (bud.width j))
    Y (count.trans_lt big) req safe full
  refine ⟨(Y ∪ C,B),subset_union_left,(Cardinal.mk_union_le Y C).trans
    (Cardinal.add_le_of_le (bud.inf j) count cap),?_,?_,?_,small,anti,apart,?_,many⟩
  · rintro R (hr | hr)
    · exact req R hr
    · exact (inside R hr).1
  · intro R hr high low Z hit
    exact expand R hr high low Z (fun D hd => hit D (Or.inr hd))
  · intro R hr new i s a test x hx y hy
    exact (inside R (hr.resolve_left new)).2 hy i s a test x (by rw [parts i a.1]; exact hx)
  · intro i s a test x hx t ht y hy
    exact sub (mem_iUnion₂.mpr ⟨t,ht,hy⟩) i s a test x (by rw [parts i a.1]; exact hx)

end Erdos601.Schedule
#print axioms Erdos601.Schedule.extendLegal
