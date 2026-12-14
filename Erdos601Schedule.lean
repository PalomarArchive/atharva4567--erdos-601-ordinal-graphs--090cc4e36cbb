module
public import Erdos601PrefixCodes
public import Erdos601ScalarFusion

@[expose] public section


namespace Erdos601.Schedule
open Set Cardinal PrefixCodes ScalarFusion
open scoped Cardinal
universe u

variable {I D J : Type u} [LinearOrder I] [WellFoundedLT I]
  [LinearOrder D] [WellFoundedLT D] [Nonempty D] [NoMaxOrder D]
  {L : I → Type u} [∀ i, LinearOrder (L i)] [∀ i, WellFoundedLT (L i)]
  [∀ i, NoMaxOrder (L i)]

/-- For each possible endpoint, fix one representative curve before the rules are known. -/
theorem families (X : D → Set D) (A : J → Set D)
    (ok : ∀ z, Available (I := I) X (A z))
    (guess : ∀ F : D → D, ∃ z, ∀ x ∈ A z, ∀ y < x, F y < x)
    (boundD : ∀ f : I → D, ∃ d, ∀ i, f i ≤ d)
    (inf : ℵ₀ ≤ #D) (short : #I ≤ #D) (few : #J ≤ #D)
    (size : ∀ i, #D ≤ #(L i))
    (room : ∀ i, ∀ f : D → L i, ∃ b, ∀ d, f d ≤ b)
    (zero : ∀ i, L i) :
    ∃ S : ∀ i, Set (I → L i), (∀ i, #(S i) ≤ #(L i)) ∧
      ∀ B : Rules L, Causal B → ∃ q : Rows L, (∀ i, q i ∈ S i) ∧ Beats B q := by
  classical
  obtain ⟨decode,code⟩ := table (I := I) X
  let test (a : D) (j : I) := range (fun b : D => fun k => min (decode b j k) a)
  have bounded (a : D) (j : I) (u : I → D) (hu : u ∈ test a j) (k : I) (_ : k < j) :
      u k ≤ a := by
    obtain ⟨b,rfl⟩ := hu
    exact min_le_right _ _
  let upper (i : I) (a : D) (f : ∀ x, x < a → L i) :=
    {b : L i | ∀ x hx, f x hx ≤ b}
  have ne (i : I) (a : D) (f : ∀ x, x < a → L i) : (upper i a f).Nonempty := by
    obtain ⟨b,h⟩ := room i (fun x => if hx : x < a then f x hx else zero i)
    exact ⟨b,fun x hx => by simpa only [dite_eq_left hx] using h x⟩
  let P (i : I) (a : D) (f : ∀ x, x < a → L i) := wellFounded_lt.min _ (ne i a f)
  have major (i : I) (a : D) (f : ∀ x, x < a → L i) : P i a f ∈ upper i a f :=
    wellFounded_lt.min_mem _ (ne i a f)
  let endpt (i : I) (f : D → L i) :=
    wellFounded_lt.min {b | ∀ d, f d ≤ b} (room i f)
  have compare (i : I) (f g : D → L i) (strict : StrictMono f)
      (same : endpt i f = endpt i g) (a : D) : ∃ b, f a ≤ g b := by
    by_contra! fail
    have top : ∀ d, f d ≤ endpt i f := wellFounded_lt.min_mem _ (room i f)
    obtain ⟨d,hd⟩ := exists_gt a
    have lt := (strict hd).trans_le (top d)
    rw [same] at lt
    exact wellFounded_lt.not_lt_min _ (show f a ∈ {b | ∀ d, g d ≤ b} from
      fun x => (fail x).le) lt
  have rep (i : I) (b : L i) : ∃ g : D → L i,
      (∃ f, StrictMono f ∧ endpt i f = b) → StrictMono g ∧ endpt i g = b := by
    by_cases h : ∃ f, StrictMono f ∧ endpt i f = b
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨fun _ => zero i,fun e => (h e).elim⟩
  choose e he using rep
  let S (i : I) := range (fun p : L i × J => fun k : I =>
    P i (thin X (A p.2) (ok p.2) k).val (fun x _ => e i p.1 x))
  refine ⟨S,fun i => Cardinal.mk_range_le.trans ?_,?_⟩
  · simp only [Cardinal.mk_prod, Cardinal.lift_id]
    exact (mul_le_mul' le_rfl (few.trans (size i))).trans
      (Cardinal.mul_eq_self (inf.trans (size i))).le
  have capacity : #(I × D) ≤ #D := by
    simp only [Cardinal.mk_prod, Cardinal.lift_id]
    exact (mul_le_mul' short le_rfl).trans (Cardinal.mul_eq_self inf).le
  obtain ⟨emb⟩ := (Cardinal.le_def _ _).mp capacity
  have raise (i : I) (a : D) (v : L i) (F : ∀ j, test a j → L i) :
      ∃ b, v < b ∧ ∀ j u, F j u < b := by
    let f (p : I × D) := F p.1 ⟨_,mem_range_self p.2⟩
    obtain ⟨c,hc⟩ := room i (Function.extend emb f (fun _ => v))
    obtain ⟨b,hb⟩ := exists_gt (max v c)
    refine ⟨b,(le_max_left _ _).trans_lt hb,?_⟩
    rintro j ⟨u,d,rfl⟩
    have h : f (j,d) ≤ c := by simpa only [emb.injective.extend_apply] using hc (emb (j,d))
    exact h.trans_lt ((le_max_right _ _).trans_lt hb)
  choose H high using raise
  refine sync_of_guess S test bounded P major H high ?_
  intro w hw
  let g (i : I) := e i (endpt i (w i))
  have hg (i : I) : StrictMono (g i) ∧ endpt i (g i) = endpt i (w i) :=
    he i _ ⟨w i,hw i,rfl⟩
  choose l hl using fun a i => compare i (w i) (g i) (hw i) (hg i).2.symm a
  choose r hr using fun a i => compare i (g i) (w i) (hg i).1 (hg i).2 a
  choose F hF using fun a => boundD (fun i => max (l a i) (r a i))
  obtain ⟨z,hz⟩ := guess F
  let t (k : I) := (thin X (A z) (ok z) k).val
  refine ⟨t,?_,?_⟩
  · intro j
    obtain ⟨a,lt,b,_,h⟩ := code (A z) (ok z) j
    refine ⟨a,lt,_,mem_range_self b,fun k hk => ?_⟩
    exact (min_eq_left (h k hk).2).trans (h k hk).1
  intro i
  refine ⟨(endpt i (w i),z),funext fun k => ?_⟩
  change P i (t k) (fun x _ => g i x) = P i (t k) (fun x _ => w i x)
  have close : ∀ y < t k, F y < t k := hz _ (thin X (A z) (ok z) k).property
  apply le_antisymm
  · apply le_of_not_gt
    apply wellFounded_lt.not_lt_min
    intro x hx
    exact (hr x i).trans (major i (t k) (fun y _ => w i y) (r x i)
      (((le_max_right _ _).trans (hF x i)).trans_lt (close x hx)))
  · apply le_of_not_gt
    apply wellFounded_lt.not_lt_min
    intro x hx
    exact (hl x i).trans (major i (t k) (fun y _ => g i y) (l x i)
      (((le_max_left _ _).trans (hF x i)).trans_lt (close x hx)))

end Erdos601.Schedule
#print axioms Erdos601.Schedule.families
