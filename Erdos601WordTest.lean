module
public import Erdos601WordPetals
public import Mathlib.SetTheory.Ordinal.Rank

@[expose] public section

namespace Erdos601.Words
open Set Cardinal Ordinal
open scoped Cardinal Ordinal
universe u
variable {κ : Cardinal.{u}} {J V : Type u}

abbrev Letter (κ : Cardinal.{u}) := K (Order.succ κ) × K κ × K κ
def falls (x y : Letter κ) := y.1 < x.1

structure Word (κ : Cardinal.{u}) where
  stem : List (Letter κ)
  last : Letter κ
  valid : (stem ++ [last]).Pairwise falls

def letters (w : Word κ) := w.stem ++ [w.last]

def Exit (w : Word κ) (c : K κ) (v : Word κ) :=
  ∃ a : Letter κ, a.2.1 = c ∧ letters w ++ [a] <+: letters v

def Test (κ : Cardinal.{u}) (b : Ordinal.{u}) : Prop :=
  ∀ w : b.ToType → Word κ, Function.Injective w →
    ∃ S : Set b.ToType, typeLT S = b ∧ ∀ i ∈ S, ∃ c, ∀ j ∈ S, ¬ Exit (w i) c (w j)

theorem wordEq {w v : Word κ} (h : letters w = letters v) : w = v := by
  cases w
  cases v
  simp [letters] at h
  obtain ⟨rfl,rfl⟩ := h
  rfl

theorem lower {w v : Word κ} {c} (h : Exit w c v) : v.last.1 < w.last.1 := by
  obtain ⟨a,_,t,eq⟩ := h
  have pair : (letters v).Pairwise falls := v.valid
  rw [← eq,List.append_assoc,List.pairwise_append] at pair
  have endmem : v.last ∈ [a] ++ t := by
    have last := congrArg List.getLast? eq
    simp [letters] at last
    exact List.mem_of_getLast? last
  exact pair.2.2 _ (by simp [letters] : w.last ∈ letters w) _ endmem

theorem noRay {r : V → V → Prop} {L : Type u} [LinearOrder L] [WellFoundedLT L]
    (d : V → ℕ) (l : V → L)
    (down : ∀ ⦃x y⦄, r x y → d x < d y)
    (less : ∀ ⦃x y⦄, r x y → l y < l x)
    (tr : ∀ ⦃x y z⦄, r x y → r y z → r x z)
    (lin : ∀ ⦃x y z⦄, r x z → r y z → x = y ∨ r x y ∨ r y x)
    (f : ℕ → V) (inj : Function.Injective f)
    (adj : ∀ n, r (f n) (f (n+1)) ∨ r (f (n+1)) (f n)) : False := by
  let good := {i : ℕ | ∀ j, i < j → r (f i) (f j)}
  have often (n : ℕ) : ∃ i ∈ good, n ≤ i := by
    obtain ⟨i,hi,mi⟩ := (wellFounded_lt (α := ℕ)).has_min
      ((d ∘ f) '' Ici n) ⟨_,n,mem_Ici.mpr le_rfl,rfl⟩
    obtain ⟨k,hk,rfl⟩ := hi
    change n ≤ k at hk
    refine ⟨k,?_,hk⟩
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      exact (adj k).resolve_right fun h => mi _ ⟨k+1,mem_Ici.mpr (hk.trans (Nat.le_succ k)),rfl⟩ (down h)
    | succ m hm ih =>
      rcases adj m with h|h
      · exact tr ih h
      rcases lin ih h with e|e|e
      · have := inj e
        omega
      · exact e
      · exact False.elim (mi _ ⟨m+1,by show n ≤ m+1; omega,rfl⟩ (down e))
  obtain ⟨i,hi,_⟩ := often 0
  obtain ⟨_,⟨j,hj,rfl⟩,minj⟩ := (wellFounded_lt (α := L)).has_min
    ((l ∘ f) '' good) ⟨_,i,hi,rfl⟩
  obtain ⟨k,hk,lt⟩ := often (j+1)
  exact minj _ ⟨k,hk,rfl⟩ (less (hj k lt))

private theorem pref {s t u : List V} (a : s <+: u) (b : t <+: u)
    (h : s.length ≤ t.length) : s <+: t := by
  rw [List.prefix_iff_eq_take] at a b
  rw [a,b]
  exact List.take_prefix_take_left h

theorem short {w v : Word κ} {c} (h : Exit w c v) :
    (letters w).length < (letters v).length := by
  obtain ⟨a,_,p⟩ := h
  simpa using p.length_le

theorem project {w v : Word κ} {c} (h : Exit w c v) : letters w <+: letters v := by
  obtain ⟨a,_,p⟩ := h
  exact (List.prefix_append _ _).trans p

theorem prior {w v z : Word κ} {c} (h : Exit w c z) (p : letters v <+: letters z)
    (lt : (letters w).length < (letters v).length) : Exit w c v := by
  obtain ⟨a,e,q⟩ := h
  exact ⟨a,e,pref q p (by simpa using lt)⟩

theorem colorEq {w z : Word κ} {c d} (h : Exit w c z) (g : Exit w d z) : c = d := by
  obtain ⟨a,rfl,p⟩ := h
  obtain ⟨b,rfl,q⟩ := g
  have e := (pref p q (by simp)).eq_of_length (by simp)
  simp at e
  rw [e]

def edge (w : J → Word κ) (x y : J ×ₗ K κ) :=
  Exit (w (ofLex x).1) (ofLex x).2 (w (ofLex y).1)

def exitsGraph (w : J → Word κ) : SimpleGraph (J ×ₗ K κ) where
  Adj x y := edge w x y ∨ edge w y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => lt_irrefl _ (short (h.elim id id))⟩

theorem safe (w : J → Word κ) (inj : Function.Injective w) : Rayless (exitsGraph w) := by
  rintro ⟨f,h,g⟩
  refine noRay (r := edge w) (fun x => (letters (w (ofLex x).1)).length)
    (fun x => (w (ofLex x).1).last.1) (fun _ _ => short) (fun _ _ => lower) ?_ ?_ f h g
  · intro x y z a b
    obtain ⟨l,e,p⟩ := a
    exact ⟨l,e,p.trans (project b)⟩
  · intro x y z a b
    rcases lt_trichotomy (letters (w (ofLex x).1)).length
      (letters (w (ofLex y).1)).length with lt|eq|gt
    · exact .inr (.inl (prior a (project b) lt))
    · have e := wordEq ((pref (project a) (project b) eq.le).eq_of_length eq)
      unfold edge at a
      rw [e] at a
      exact .inl (ofLex.injective (Prod.ext (inj e) (colorEq a b)))
    · exact .inr (.inr (prior b (project a) gt))

theorem product [LinearOrder J] [WellFoundedLT J] :
    typeLT (J ×ₗ K κ) = κ.ord * typeLT J := by
  change Ordinal.type (Prod.Lex ((· < ·) : J → J → Prop)
    ((· < ·) : K κ → K κ → Prop)) = _
  rw [Ordinal.type_prod_lex, Ordinal.type_toType]

noncomputable def blocks (κ : Cardinal.{u}) (b : Ordinal.{u}) :
    (b.ToType ×ₗ K κ) ≃o (κ.ord * b).ToType :=
  OrderIso.ofRelIsoLT (Ordinal.type_eq.mp
    (show typeLT (b.ToType ×ₗ K κ) = typeLT (κ.ord * b).ToType by
      rw [product,type_toType,type_toType])).some

theorem of_partition {b : Ordinal.{u}} (pos : 0 < κ)
    (part : Partition (κ.ord * b)) : Test κ b := by
  intro w inj
  let e := (blocks κ b).symm
  have ray : Rayless ((exitsGraph w).comap e) := by
    rintro ⟨f,h,g⟩
    exact safe w inj ⟨e ∘ f,e.injective.comp h,g⟩
  obtain ⟨A,free,full⟩ := part _ ray
  let S := range (fun x : A => (ofLex (e x.val)).1)
  refine ⟨S,le_antisymm ((OrderEmbedding.subtype _).ltEmbedding.ordinal_type_le.trans_eq
    (type_toType b)) ?_,?_⟩
  · let f : A → S ×ₗ K κ := fun x =>
      toLex (⟨(ofLex (e x.val)).1,mem_range_self x⟩,(ofLex (e x.val)).2)
    have mono : StrictMono f := by
      intro x y xy
      rcases Prod.Lex.lt_iff.mp (e.strictMono (show x.val < y.val from xy)) with h|⟨h,k⟩
      · exact Prod.Lex.lt_iff.mpr (.inl h)
      · exact Prod.Lex.lt_iff.mpr (.inr ⟨Subtype.ext h,k⟩)
    have bound := (OrderEmbedding.ofStrictMono f mono).ltEmbedding.ordinal_type_le
    rw [product,full] at bound
    by_contra! lt
    exact (mul_lt_mul_of_pos_left lt (Cardinal.ord_pos.mpr pos)).not_ge bound
  · rintro _ ⟨x,rfl⟩
    refine ⟨(ofLex (e x.val)).2,?_⟩
    rintro _ ⟨y,rfl⟩ h
    exact free x.property y.property (show (exitsGraph w).Adj (e x.val) (e y.val) from .inl h)

end Erdos601.Words
#print axioms Erdos601.Words.of_partition
#print axioms Erdos601.Words.safe
