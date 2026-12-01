module

public import TuringJump.Degrees.Labels
public import TuringJump.Degrees.CountableJoin

/-! # Actual labeled antichains for countably enumerated relations

Occurrence labels avoid imposing an injective enumeration of a relation.
Antichain coding parameters are not assumed or constructed in this file.
-/

@[expose] public section

namespace TuringJump.Coding

open ClassicalDegree

/-- The full finite label law, realized below from the original relation. -/
def LabelOrder {ι : Type*} (b : ClassicalDegree) (c : ι → ClassicalDegree) : Prop :=
  ∀ x y : ClassicalDegree, x ≤ b → y ≤ b → ∀ i : ι, ∀ J : List ι,
    (x ⊔ c i ≤ y ⊔ listJoin (J.map c) ↔ x ≤ y ∧ i ∈ J)

private theorem label_singleton {ι : Type*} {b : ClassicalDegree} {c : ι → ClassicalDegree}
    (hc : LabelOrder b c) {x y : ClassicalDegree} (hx : x ≤ b) (hy : y ≤ b) (i j : ι) :
    x ⊔ c i ≤ y ⊔ c j ↔ x ≤ y ∧ i = j := by
  simpa [listJoin] using hc x y hx hy i [j]

theorem LabelOrder.sup_eq_iff {ι : Type*} {b : ClassicalDegree} {c : ι → ClassicalDegree}
    (hc : LabelOrder b c) {x y : ClassicalDegree} (hx : x ≤ b) (hy : y ≤ b) (i j : ι) :
    x ⊔ c i = y ⊔ c j ↔ x = y ∧ i = j := by
  constructor
  · intro h
    have h₁ := (label_singleton hc hx hy i j).mp (le_of_eq h)
    have h₂ := (label_singleton hc hy hx j i).mp (le_of_eq h.symm)
    exact ⟨le_antisymm h₁.1 h₂.1,h₁.2⟩
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem label_le_join {ι : Type*} {b : ClassicalDegree} {c : ι → ClassicalDegree}
    (hc : LabelOrder b c) (i : ι) (J : List ι) :
    c i ≤ listJoin (J.map c) ↔ i ∈ J := by
  simpa using hc ⊥ ⊥ bot_le bot_le i J

def coordinateLabels {n : Nat} (c : Nat × Fin n → ClassicalDegree) (i : Fin n) : Set ClassicalDegree :=
  Set.range (fun row => c (row,i))

def graphLabels {n : Nat} (r : Nat → Fin n → ClassicalDegree)
    (c : Nat × Fin n → ClassicalDegree) (i : Fin n) : Set ClassicalDegree :=
  Set.range (fun row => r row i ⊔ c (row,i))

def tupleLabels {n : Nat} (c : Nat × Fin n → ClassicalDegree) : Set ClassicalDegree :=
  Set.range (fun row => listJoin (List.ofFn (fun i : Fin n => c (row,i))))

/-- The semantic finite relation template; replacing these set predicates by
actual antichain formulas is a separate construction. -/
def relationTemplate {n : Nat} (b : ClassicalDegree)
    (C E : Fin n → Set ClassicalDegree) (S : Set ClassicalDegree)
    (x : Fin n → ClassicalDegree) : Prop :=
  ∃ v : Fin n → ClassicalDegree,
    (∀ i, x i ≤ b ∧ v i ∈ C i ∧ x i ⊔ v i ∈ E i) ∧
      listJoin (List.ofFn v) ∈ S

theorem coordinateLabels_antichain {n : Nat} {b : ClassicalDegree}
    {c : Nat × Fin n → ClassicalDegree} (hc : LabelOrder b c) (i : Fin n) :
    IsAntichain (· ≤ ·) (coordinateLabels c i) := by
  rintro x ⟨row,rfl⟩ y ⟨other,rfl⟩ hne hle
  have h := (label_singleton hc (x := ⊥) (y := ⊥) bot_le bot_le (row,i) (other,i)).mp
    (by simpa using hle)
  exact hne (congrArg c h.2)

theorem graphLabels_antichain {n : Nat} {b : ClassicalDegree}
    {r : Nat → Fin n → ClassicalDegree} {c : Nat × Fin n → ClassicalDegree}
    (hc : LabelOrder b c) (hr : ∀ row i, r row i ≤ b) (i : Fin n) :
    IsAntichain (· ≤ ·) (graphLabels r c i) := by
  rintro x ⟨row,rfl⟩ y ⟨other,rfl⟩ hne hle
  have h := (label_singleton hc (hr row i) (hr other i) (row,i) (other,i)).mp hle
  have he : row = other := congrArg Prod.fst h.2
  exact hne (by rw [he])

theorem tupleLabels_antichain {n : Nat} {b : ClassicalDegree}
    {c : Nat × Fin n → ClassicalDegree} (hc : LabelOrder b c) :
    IsAntichain (· ≤ ·) (tupleLabels c) := by
  rintro x ⟨row,rfl⟩ y ⟨other,rfl⟩ hne hle
  cases n with
  | zero => exact hne (by simp [listJoin])
  | succ n =>
    let i : Fin (n+1) := 0
    have hi : c (row,i) ≤ listJoin (List.ofFn (fun j : Fin (n+1) => c (row,j))) :=
      le_listJoin_of_mem (List.mem_ofFn.mpr ⟨i,rfl⟩)
    have hm := (label_le_join hc (row,i) (List.ofFn (fun j : Fin (n+1) => (other,j)))).mp
      (by simpa only [List.map_ofFn,Function.comp_def] using le_trans hi hle)
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp hm
    have he : other = row := congrArg Prod.fst hj
    exact hne (by rw [he])

/-- Independence recovers exactly the original tuple, with all repetitions allowed. -/
theorem relationTemplate_iff {n : Nat} {b : ClassicalDegree}
    {r : Nat → Fin n → ClassicalDegree} {c : Nat × Fin n → ClassicalDegree}
    (hc : LabelOrder b c) (hr : ∀ row i, r row i ≤ b) (x : Fin n → ClassicalDegree) :
    relationTemplate b (coordinateLabels c) (graphLabels r c) (tupleLabels c) x ↔
      ∃ row, x = r row := by
  constructor
  · rintro ⟨v,hv,row,hrow⟩
    have heval : ∀ i, ∃ k, v i = c (k,i) ∧ x i = r k i := by
      intro i
      obtain ⟨k,hk⟩ := (hv i).2.1
      obtain ⟨j,hj⟩ := (hv i).2.2
      have he := (hc.sup_eq_iff (hv i).1 (hr j i) (k,i) (j,i)).mp
        (by simpa only [hk] using hj.symm)
      have he' : k = j := congrArg Prod.fst he.2
      exact ⟨k,hk.symm,by simpa only [← he'] using he.1⟩
    refine ⟨row,?_⟩
    funext i
    obtain ⟨k,hk,hx⟩ := heval i
    have hmem : c (k,i) ≤ listJoin (List.ofFn v) :=
      hk ▸ le_listJoin_of_mem (List.mem_ofFn.mpr ⟨i,rfl⟩)
    have hle : c (k,i) ≤ listJoin ((List.ofFn (fun j : Fin n => (row,j))).map c) := by
      simpa only [List.map_ofFn,Function.comp_def,hrow] using hmem
    have hm := (label_le_join hc (k,i) _).mp hle
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp hm
    have he : row = k := congrArg Prod.fst hj
    simpa only [← he] using hx
  · rintro ⟨row,rfl⟩
    exact ⟨fun i => c (row,i),fun i => ⟨hr row i,⟨row,rfl⟩,⟨row,rfl⟩⟩,row,rfl⟩

/-- All labels and antichains are constructed from the original enumerated relation. -/
theorem exists_relation_labels {n : Nat} (r : Nat → Fin n → ClassicalDegree) :
    ∃ b : ClassicalDegree, ∃ c : Nat × Fin n → ClassicalDegree,
      (∀ i, c i ≤ jump b) ∧ (∀ row i, r row i ≤ b) ∧
      (∀ i, IsAntichain (· ≤ ·) (coordinateLabels c i)) ∧
      (∀ i, IsAntichain (· ≤ ·) (graphLabels r c i)) ∧
      IsAntichain (· ≤ ·) (tupleLabels c) ∧
      ∀ x, relationTemplate b (coordinateLabels c) (graphLabels r c) (tupleLabels c) x ↔
        ∃ row, x = r row := by
  let d : Nat → ClassicalDegree := fun row => Finset.univ.sup (r row)
  obtain ⟨b,hb⟩ := exists_upperBound_sequence d
  have hr : ∀ row i, r row i ≤ b := fun row i =>
    le_trans (Finset.le_sup (f := r row) (Finset.mem_univ i)) (hb row)
  obtain ⟨c,hlow,hc⟩ := exists_low_degree_labels b (Nat × Fin n)
  exact ⟨b,c,hlow,hr,coordinateLabels_antichain hc,graphLabels_antichain hc hr,
    tupleLabels_antichain hc,relationTemplate_iff hc hr⟩

private theorem listJoin_le {l : List ClassicalDegree} {q : ClassicalDegree}
    (h : ∀ d ∈ l, d ≤ q) : listJoin l ≤ q := by
  induction l with
  | nil => exact bot_le
  | cons d l ih =>
    exact sup_le (h d (by simp)) (ih (fun a ha => h a (by simp [ha])))

/-- Countable arbitrary relations, including empty relations and arity zero,
have actual bounded antichains with the exact finite semantic template. -/
theorem exists_countable_relation_labels {n : Nat}
    (R : Set (Fin n → ClassicalDegree)) (hR : R.Countable) :
    ∃ b : ClassicalDegree, ∃ C E : Fin n → Set ClassicalDegree, ∃ S : Set ClassicalDegree,
      (∀ i, (C i).Countable ∧ IsAntichain (· ≤ ·) (C i) ∧ ∀ a ∈ C i, a ≤ jump b) ∧
      (∀ i, (E i).Countable ∧ IsAntichain (· ≤ ·) (E i) ∧ ∀ a ∈ E i, a ≤ jump b) ∧
      S.Countable ∧ IsAntichain (· ≤ ·) S ∧ (∀ a ∈ S, a ≤ jump b) ∧
      ∀ x, relationTemplate b C E S x ↔ x ∈ R := by
  classical
  by_cases hne : R.Nonempty
  · obtain ⟨r,hrange⟩ := hR.exists_eq_range hne
    obtain ⟨b,c,hlow,hr,hC,hE,hS,htemplate⟩ := exists_relation_labels r
    refine ⟨b,coordinateLabels c,graphLabels r c,tupleLabels c,?_,?_,
      Set.countable_range _,hS,?_,?_⟩
    · intro i
      refine ⟨Set.countable_range _,hC i,?_⟩
      rintro a ⟨row,rfl⟩
      exact hlow (row,i)
    · intro i
      refine ⟨Set.countable_range _,hE i,?_⟩
      rintro a ⟨row,rfl⟩
      exact sup_le (le_trans (hr row i) (le_jump b)) (hlow (row,i))
    · rintro a ⟨row,rfl⟩
      apply listJoin_le
      intro d hd
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
      exact hlow (row,i)
    · intro x
      rw [htemplate,hrange]
      exact ⟨fun ⟨row,h⟩ => ⟨row,h.symm⟩,fun ⟨row,h⟩ => ⟨row,h.symm⟩⟩
  · have he : R = ∅ := by
      ext x
      exact ⟨fun hx => (hne ⟨x,hx⟩).elim,fun hx => hx.elim⟩
    refine ⟨⊥,fun _ => ∅,fun _ => ∅,∅,?_,?_,Set.countable_empty,IsAntichain.empty,?_,?_⟩
    · intro i
      exact ⟨Set.countable_empty,IsAntichain.empty,by simp⟩
    · intro i
      exact ⟨Set.countable_empty,IsAntichain.empty,by simp⟩
    · simp
    · intro x
      simp [relationTemplate,he]

end TuringJump.Coding
