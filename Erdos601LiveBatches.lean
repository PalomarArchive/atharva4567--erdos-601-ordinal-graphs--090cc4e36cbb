module
public import Erdos601CausalPlay
public import Erdos601ForestRestore

@[expose] public section


namespace Erdos601.Schedule
open ScalarFusion Set Cardinal Ordinal
open scoped Cardinal
universe u
variable {I V : Type u} [LinearOrder I] {L : I → Type u}

/-- One batch, indexed by the full schedules of its row. -/
abbrev Parts (L : I → Type u) (V : Type u) := ∀ i, (I → L i) → Set V

def Alive (S : ∀ i, Set (I → L i)) (q : Rows L) (j i : I) (s : I → L i) :=
  i < j ∧ s ∈ S i ∧ ∀ k, i < k → k < j → s k = q i k

def Live (S : ∀ i, Set (I → L i)) (q : Rows L) (A : Parts L V) (j : I) : Set V :=
  {x | ∃ i s, Alive S q j i s ∧ x ∈ A i s}

def Avoid (G : SimpleGraph V) (x y : V) := x ≠ y ∧ ¬ G.Adj x y

/-- Conditions checked at each birth. The earlier batch is filtered through
the birth stage, inclusive. -/
structure Birth (G : SimpleGraph V) (S : ∀ i, Set (I → L i)) (q : Rows L)
    (A : Parts L V) (j : I) : Prop where
  anti : GraphIndependent G (⋃ s ∈ S j, A j s)
  apart : ∀ s ∈ S j, ∀ t ∈ S j, s ≠ t → Disjoint (A j s) (A j t)
  safe : ∀ i s, Alive S q j i s → s j = q i j →
    ∀ x ∈ A i s, ∀ t ∈ S j, ∀ y ∈ A j t, Avoid G x y

variable {G : SimpleGraph V} {S : ∀ i, Set (I → L i)} {q : Rows L} {A : Parts L V}

theorem compareLive {j : I} (birth : ∀ k < j, Birth G S q A k)
    {i k : I} {s : I → L i} {t : I → L k} {x y : V}
    (hs : Alive S q j i s) (ht : Alive S q j k t)
    (hx : x ∈ A i s) (hy : y ∈ A k t) (lt : i < k) : Avoid G x y :=
  (birth k ht.1).safe i s ⟨lt,hs.2.1,fun a ha hk => hs.2.2 a ha (hk.trans ht.1)⟩
    (hs.2.2 k lt ht.1) x hx t ht.2.1 y hy

/-- At every proper cut, including infinite limits, the actual union is
independent and each surviving vertex has one batch and one schedule. -/
theorem liveInvariant {j : I} (birth : ∀ k < j, Birth G S q A k) :
    GraphIndependent G (Live S q A j) ∧
    ∀ x ∈ Live S q A j, ∃! u : Σ i, I → L i, Alive S q j u.1 u.2 ∧ x ∈ A u.1 u.2 := by
  constructor
  · rintro x y ⟨i,s,hs,hx⟩ ⟨k,t,ht,hy⟩ edge
    rcases lt_trichotomy i k with lt | eq | gt
    · exact (compareLive birth hs ht hx hy lt).2 edge
    · subst k
      exact (birth i hs.1).anti (mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨hs.2.1,hx⟩⟩)
        (mem_iUnion.mpr ⟨t,mem_iUnion.mpr ⟨ht.2.1,hy⟩⟩) edge
    · exact (compareLive birth ht hs hy hx gt).2 edge.symm
  · rintro x ⟨i,s,hs,hx⟩
    refine ⟨⟨i,s⟩,⟨hs,hx⟩,?_⟩
    rintro ⟨k,t⟩ ⟨ht,hy⟩
    change Alive S q j k t at ht
    change x ∈ A k t at hy
    rcases lt_trichotomy i k with lt | eq | gt
    · exact ((compareLive birth hs ht hx hy lt).1 rfl).elim
    · subst k
      by_cases same : s = t
      · subst t; rfl
      · exact (disjoint_left.mp ((birth i hs.1).apart s hs.2.1 t ht.2.1 same) hx hy).elim
    · exact ((compareLive birth ht hs hy hx gt).1 rfl).elim

theorem liveSmall {κ : Cardinal.{u}} (inf : ℵ₀ ≤ κ) {j : I}
    (short : #(Iio j) < κ.ord.cof)
    (size : ∀ i < j, #(⋃ s ∈ S i, A i s) < κ) :
    #(Live S q A j) < κ := by
  let P (i : Iio j) := ⋃ s ∈ S i.val, A i.val s
  have sub : Live S q A j ⊆ ⋃ i, P i := by
    rintro x ⟨i,s,hs,hx⟩
    exact mem_iUnion.mpr ⟨⟨i,hs.1⟩,mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨hs.2.1,hx⟩⟩⟩
  exact (Cardinal.mk_le_mk_of_subset sub).trans_lt ((Cardinal.mk_iUnion_le P).trans_lt
    (Cardinal.mul_lt_of_lt inf (short.trans_le (Ordinal.cof_ord_le κ))
      (Cardinal.iSup_lt_of_lt_cof_ord short (fun i => size i.val i.property))))

theorem finalIndependent (birth : ∀ k, Birth G S q A k) (valid : ∀ i, q i ∈ S i) :
    GraphIndependent G (⋃ i, A i (q i)) := by
  have safe (i k : I) (lt : i < k) (x y : V) (hx : x ∈ A i (q i)) (hy : y ∈ A k (q k)) :
      Avoid G x y :=
    (birth k).safe i (q i) ⟨lt,valid i,fun _ _ _ => rfl⟩ rfl x hx (q k) (valid k) y hy
  intro x y hx hy edge
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨k,hk⟩ := mem_iUnion.mp hy
  rcases lt_trichotomy i k with lt | eq | gt
  · exact (safe i k lt x y hi hk).2 edge
  · subst k
    exact (birth i).anti (mem_iUnion.mpr ⟨q i,mem_iUnion.mpr ⟨valid i,hi⟩⟩)
      (mem_iUnion.mpr ⟨q i,mem_iUnion.mpr ⟨valid i,hk⟩⟩) edge
  · exact (safe k i gt y x hk hi).2 edge.symm

end Erdos601.Schedule
#print axioms Erdos601.Schedule.liveInvariant
#print axioms Erdos601.Schedule.liveSmall
#print axioms Erdos601.Schedule.finalIndependent
