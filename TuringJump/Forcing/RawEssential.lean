module

public import TuringJump.Forcing.EssentialTest
public import TuringJump.Forcing.EffectivePath

/-! # Raw-row essential trees

The runtime width is an ordinary input. Only row legality is asserted primitive
recursive; the family of bad functionals is arbitrary.
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Forcing.RawEssential

/-- All rows have the supplied runtime width. -/
def rowLegal (p : Nat × List (List Bool)) : Bool :=
  decide (∀ row ∈ p.2, row.length = p.1)

theorem primrec_rowLegal : Primrec rowLegal := by
  have h : PrimrecRel (fun (row : List Bool) (k : Nat) => row.length = k) :=
    Primrec.eq.comp (Primrec.list_length.comp .fst) .snd
  exact (h.forall_mem_list.comp .snd .fst).decide

@[simp] theorem rowLegal_eq_true_iff (k : Nat) (w : List (List Bool)) :
    rowLegal (k,w) = true ↔ ∀ row ∈ w, row.length = k := by
  simp [rowLegal]

/-- Legal rows together with actual essential hitting, without a coded bad family. -/
def rawEssential (F : FiniteFunctional) (bad : Set FiniteFunctional) (k : Nat)
    (w : List (List Bool)) : Prop :=
  (∀ row ∈ w, row.length = k) ∧
    ∀ G ∈ bad, Condition.FunctionalExtension G F →
      ∃ a ∈ G.axioms, a ∉ F.axioms ∧
        ∃ i < k, Compatible a.use (EssentialTest.column w i)


/-- The raw finite-alphabet tree, with legality enforced even at width zero. -/
def tree (F : FiniteFunctional) (bad : Set FiniteFunctional) (k : Nat) :
    Set (List (List Bool)) := {w | rawEssential F bad k w}

theorem map_vectors_mem_iff (F bad k) (w : List (List.Vector Bool k)) :
    w.map List.Vector.toList ∈ tree F bad k ↔ Essential F bad k w := by
  constructor
  · intro h G hG he
    obtain ⟨a,ha,hn,i,hi,hc⟩ := h.2 G hG he
    exact ⟨a,ha,hn,⟨i,hi⟩, (EssentialTest.column_vectors w (⟨i,hi⟩ : Fin k)) ▸ hc⟩
  · intro h
    refine ⟨?_, ?_⟩
    · intro row hr
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hr
      exact v.property
    · intro G hG he
      obtain ⟨a,ha,hn,i,hc⟩ := h G hG he
      exact ⟨a,ha,hn,i.val,i.isLt,by simpa using hc⟩

private theorem compatible_prefix_right {s t u : BinaryString}
    (h : Compatible s t) (hp : u <+: t) : Compatible s u := by
  rcases h with h | h
  · exact List.prefix_or_prefix_of_prefix h hp
  · exact Or.inr (hp.trans h)

theorem tree_prefix {F bad k} {u w : List (List Bool)}
    (hp : u <+: w) (hw : w ∈ tree F bad k) : u ∈ tree F bad k := by
  refine ⟨fun row hr => hw.1 row (hp.sublist.subset hr), ?_⟩
  intro G hG he
  obtain ⟨a,ha,hn,i,hi,hc⟩ := hw.2 G hG he
  exact ⟨a,ha,hn,i,hi,compatible_prefix_right hc (hp.map _)⟩


/-- Every legal raw word is the image of a genuine word of length-k vectors. -/
theorem exists_vectors {k : Nat} {w : List (List Bool)}
    (h : ∀ row ∈ w, row.length = k) :
    ∃ v : List (List.Vector Bool k), v.map List.Vector.toList = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons row w ih =>
    obtain ⟨v,hv⟩ := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    exact ⟨⟨row, h row (by simp)⟩ :: v, by simp [hv]⟩

theorem all_levels_iff (F bad k) :
    (∀ n, ∃ w : List (List Bool), w.length = n ∧ w ∈ tree F bad k) ↔
    (∀ n, ∃ w : List (List.Vector Bool k), w.length = n ∧ Essential F bad k w) := by
  constructor
  · intro h n
    obtain ⟨w,hlen,hw⟩ := h n
    obtain ⟨v,hv⟩ := exists_vectors hw.1
    refine ⟨v, ?_, (map_vectors_mem_iff F bad k v).mp ?_⟩
    · have := congrArg List.length hv
      simpa [hlen] using this
    · simpa [hv] using hw
  · intro h n
    obtain ⟨v,hlen,hv⟩ := h n
    exact ⟨v.map List.Vector.toList, by simpa using hlen,
      (map_vectors_mem_iff F bad k v).mpr hv⟩


end TuringJump.Forcing.RawEssential
