module
public import Erdos601Synchronization

@[expose] public section


namespace Erdos601.Schedule
open ScalarFusion Set Cardinal
open scoped Cardinal
universe u

variable {I : Type u} [LinearOrder I] [WellFoundedLT I]
  {L : I → Type u} [∀ i, LinearOrder (L i)]
  {State : I → Type u}

abbrev Past (State : I → Type u) (j : I) := ∀ i, i < j → State i

/-- A legal move can depend on all past states, including empty surviving
batches. Only the strict triangle of answers is visible to a bound. -/
theorem causalPlay [∀ i, Nonempty (State i)]
    (S : ∀ i, Set (I → L i))
    (sync : ∀ B : Rules L, Causal B → ∃ q : Rows L, (∀ i, q i ∈ S i) ∧ Beats B q)
    (zero : ∀ i, L i)
    (legal : ∀ j, Past State j → Rows L → State j → Prop)
    (locality : ∀ j old q r x, (∀ i k, i < k → k ≤ j → q i k = r i k) →
      legal j old q x → legal j old r x)
    (extend : ∀ j (old : Past State j) (q : Rows L),
      (∀ i hi, legal i (fun k hk => old k (hk.trans hi)) q (old i hi)) →
      ∃ b : ∀ i, L i, ∀ r : Rows L, (∀ i k, i < k → k < j → q i k = r i k) →
        (∀ i, i < j → b i < r i j) → ∃ x, legal j old r x) :
    ∃ (q : Rows L) (s : ∀ i, State i), (∀ i, q i ∈ S i) ∧
      ∀ j, legal j (fun i _ => s i) q (s j) := by
  classical
  let past (j : I) (q : Rows L) : Rows L :=
    fun i k => if i < k ∧ k < j then q i k else zero i
  let now (j : I) (q : Rows L) : Rows L :=
    fun i k => if i < k ∧ k ≤ j then q i k else zero i
  have chooseBound (j : I) (old : Past State j) (q : Rows L) :
      ∃ b : ∀ i, L i,
      (∀ i hi, legal i (fun k hk => old k (hk.trans hi)) q (old i hi)) →
      ∀ r : Rows L, (∀ i k, i < k → k < j → q i k = r i k) →
        (∀ i, i < j → b i < r i j) → ∃ x, legal j old r x := by
    by_cases ok : ∀ i hi, legal i (fun k hk => old k (hk.trans hi)) q (old i hi)
    · obtain ⟨b,hb⟩ := extend j old q ok
      exact ⟨b,fun _ => hb⟩
    · exact ⟨zero,fun h => (ok h).elim⟩
  choose bound hb using chooseBound
  have chooseState (j : I) (old : Past State j) (q : Rows L) :
      ∃ x, (∃ y, legal j old q y) → legal j old q x := by
    by_cases h : ∃ y, legal j old q y
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨Classical.arbitrary _,fun e => (h e).elim⟩
  choose pick hp using chooseState
  let run (q : Rows L) : ∀ i, State i :=
    wellFounded_lt.fix (fun j old => pick j old (now j q))
  have unfoldRun (q : Rows L) (j : I) :
      run q j = pick j (fun i _ => run q i) (now j q) :=
    wellFounded_lt.fix_eq (fun j old => pick j old (now j q)) j
  have same (q r : Rows L) (j : I)
      (eq : ∀ i k, i < k → k ≤ j → q i k = r i k) : run q j = run r j := by
    induction j using (wellFounded_lt (α := I)).induction with
    | h j ih =>
      have prev : (fun i (_ : i < j) => run q i) = (fun i _ => run r i) := by
        funext i hi
        exact ih i hi (fun a k ha hk => eq a k ha (hk.trans hi.le))
      have cur : now j q = now j r := by
        funext i k
        unfold now
        split
        · next h => exact eq i k h.1 h.2
        · rfl
      rw [unfoldRun q j,unfoldRun r j,prev,cur]
  let B : Rules L := fun j q => bound j (fun i _ => run q i) (past j q)
  have causal : Causal B := by
    intro j q r eq
    have prev : (fun i (_ : i < j) => run q i) = (fun i _ => run r i) := by
      funext i hi
      exact same q r i (fun a k ha hk => eq a k ha (hk.trans_lt hi))
    have cur : past j q = past j r := by
      funext i k
      unfold past
      split
      · next h => exact eq i k h.1 h.2
      · rfl
    unfold B
    rw [prev,cur]
  obtain ⟨q,hq,win⟩ := sync B causal
  refine ⟨q,run q,hq,?_⟩
  intro j
  induction j using (wellFounded_lt (α := I)).induction with
  | h j ih =>
    have prev (i : I) (hi : i < j) :
        legal i (fun k _ => run q k) (past j q) (run q i) := by
      apply locality i _ q _ _ _ (ih i hi)
      intro a k ha hk
      exact (ite_eq_left (And.intro ha (hk.trans_lt hi))).symm
    have ex := hb j (fun i _ => run q i) (past j q) prev q
      (fun i k ha hk => ite_eq_left ⟨ha,hk⟩) (fun i hi => win i j hi)
    rw [unfoldRun q j]
    apply locality j _ (now j q) _ _ (fun i k ha hk => ite_eq_left ⟨ha,hk⟩)
    apply hp
    obtain ⟨x,hx⟩ := ex
    exact ⟨x,locality j _ q _ x (fun i k ha hk => (ite_eq_left (And.intro ha hk)).symm) hx⟩

end Erdos601.Schedule
#print axioms Erdos601.Schedule.causalPlay
