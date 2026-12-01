module

public import TuringJump.Cohen.Labels
public import TuringJump.Degrees.Jump

/-! # Constructed independent degree labels over a countable index type -/

@[expose] public section

namespace TuringJump.ClassicalDegree

/-- Finite degree join, with the legitimate empty case. -/
def listJoin (l : List ClassicalDegree) : ClassicalDegree := l.foldr (· ⊔ ·) ⊥

theorem le_listJoin_of_mem {a : ClassicalDegree} {l : List ClassicalDegree}
    (ha : a ∈ l) : a ≤ listJoin l := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact le_sup_left
    · exact le_trans (ih ha) le_sup_right

theorem listJoin_ofFn {n : Nat} (v : Fin n → ClassicalDegree) :
    listJoin (List.ofFn v) = Finset.univ.sup v := by
  classical
  rw [listJoin,List.foldr_sup_eq_sup_toFinset]
  apply le_antisymm
  · apply Finset.sup_le
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp ha)
    exact Finset.le_sup (Finset.mem_univ i)
  · apply Finset.sup_le
    intro i _
    exact Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩))

theorem ofSet_finiteColumnJoin (G : Set ℕ) (J : List ℕ) :
    ofSet (finiteColumnJoin G J) = listJoin (J.map (fun i => ofSet (column G i))) := by
  induction J with
  | nil => rfl
  | cons i J ih =>
    simp only [finiteColumnJoin,List.map_cons,listJoin,List.foldr_cons,←ofSet_sup]
    exact congrArg (fun d => ofSet (column G i) ⊔ d) ih

/-- The quotient order law for a specified real label family. Keeping G explicit retains its
uniform oracle presentation. -/
theorem columnLabels_order (B G : Set ℕ) (ι : Type*) [Encodable ι]
    (hlabels : ∀ X Y : Set ℕ, SetReducible X B → SetReducible Y B → ∀ i J,
      (SetReducible (setJoin X (column G i)) (setJoin Y (finiteColumnJoin G J)) ↔
        SetReducible X Y ∧ i ∈ J)) :
    let c : ι → ClassicalDegree := fun i => ofSet (column G (Encodable.encode i))
    ∀ x y : ClassicalDegree, x ≤ ofSet B → y ≤ ofSet B → ∀ i : ι, ∀ J : List ι,
      (x ⊔ c i ≤ y ⊔ listJoin (J.map c) ↔ x ≤ y ∧ i ∈ J) := by
  let c : ι → ClassicalDegree := fun i => ofSet (column G (Encodable.encode i))
  dsimp only
  intro x y hx hy i J
  induction x using Quotient.inductionOn with | h X =>
  induction y using Quotient.inductionOn with | h Y =>
  have hjoin : listJoin (J.map c) = ofSet (finiteColumnJoin G (J.map Encodable.encode)) := by
    simpa only [List.map_map,Function.comp_def] using
      (ofSet_finiteColumnJoin G (J.map Encodable.encode)).symm
  rw [hjoin]
  change SetReducible (setJoin X (column G (Encodable.encode i)))
    (setJoin Y (finiteColumnJoin G (J.map Encodable.encode))) ↔ SetReducible X Y ∧ i ∈ J
  rw [hlabels X Y hx hy (Encodable.encode i) (J.map Encodable.encode)]
  apply and_congr_right
  intro _
  constructor
  · intro hm
    obtain ⟨j,hj,he⟩ := List.mem_map.mp hm
    have heq : j = i := Encodable.encode_injective he
    exact heq ▸ hj
  · intro hi
    exact List.mem_map.mpr ⟨i,hi,rfl⟩

/-- Actual low Cohen labels realize the full finite label order law for any
countable family of names; this constructs the labels from the original base. -/
theorem exists_low_degree_labels (b : ClassicalDegree) (ι : Type*) [Countable ι] :
    ∃ c : ι → ClassicalDegree,
      (∀ i, c i ≤ jump b) ∧
      ∀ x y : ClassicalDegree, x ≤ b → y ≤ b → ∀ i : ι, ∀ J : List ι,
        (x ⊔ c i ≤ y ⊔ listJoin (J.map c) ↔ x ≤ y ∧ i ∈ J) := by
  classical
  let := Encodable.ofCountable ι
  induction b using Quotient.inductionOn with | h B =>
  obtain ⟨G,_,hG,_,hlabels⟩ := TuringJump.exists_low_cohen_labels B
  refine ⟨fun i => ofSet (column G (Encodable.encode i)),?_,columnLabels_order B G ι hlabels⟩
  intro i
  exact SetReducible.trans (column_reducible G (Encodable.encode i)) hG

end TuringJump.ClassicalDegree
