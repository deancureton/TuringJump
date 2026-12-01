module

import TuringJump.Computability.List

public import TuringJump.Coding.PerfectFusion.Products

/-! Finite compatibility for perfect fusion. The common refiner is constructed
from the longer words of comparable leaf pairs, with duplicates removed. Both
coverage clauses are checked; no old leaf can be discarded. -/

@[expose] public section
namespace TuringJump.Coding.PerfectFusion

/-- Every leaf on either side has a comparable leaf on the other side. -/
def RawCompatible (p q : RawCondition) : Prop :=
  (∀ u ∈ p, ∃ v ∈ q, u <+: v ∨ v <+: u) ∧
  (∀ v ∈ q, ∃ u ∈ p, u <+: v ∨ v <+: u)

instance (p q : RawCondition) : Decidable (RawCompatible p q) :=
  inferInstanceAs (Decidable ((∀ u ∈ p, ∃ v ∈ q, u <+: v ∨ v <+: u) ∧
    (∀ v ∈ q, ∃ u ∈ p, u <+: v ∨ v <+: u)))

/-- The filtered union contains exactly the longer words of comparable pairs. -/
def commonLeaves (p q : RawCondition) : RawCondition :=
  ((p ++ q).filter fun w =>
    decide ((∃ u ∈ p, u <+: w) ∧ (∃ v ∈ q, v <+: w))).dedup

@[simp] theorem mem_commonLeaves {p q : RawCondition} {w : List Bool} :
    w ∈ commonLeaves p q ↔
      (w ∈ p ∨ w ∈ q) ∧ (∃ u ∈ p, u <+: w) ∧ (∃ v ∈ q, v <+: w) := by
  simp only [commonLeaves, List.mem_dedup, List.mem_filter, List.mem_append,
    decide_eq_true_eq]


private theorem leaf_eq_of_prefix {p : RawCondition} (hp : Valid p)
    {u v : List Bool} (hu : u ∈ p) (hv : v ∈ p) (h : u <+: v) : u = v := by
  let : Std.Symm Incomparable := ⟨fun _ _ h => ⟨h.2, h.1⟩⟩
  by_contra hne
  exact (hp.2.forall hu hv hne).1 h

private theorem common_eq_of_prefix {p q : RawCondition} (hp : Valid p) (hq : Valid q)
    {u v : List Bool} (hu : u ∈ commonLeaves p q) (hv : v ∈ commonLeaves p q)
    (h : u <+: v) : u = v := by
  obtain ⟨hu, hup, huq⟩ := mem_commonLeaves.mp hu
  obtain ⟨hv, hvp, hvq⟩ := mem_commonLeaves.mp hv
  rcases hu with hu | hu
  · rcases hv with hv | hv
    · exact leaf_eq_of_prefix hp hu hv h
    · obtain ⟨b, hb, hbu⟩ := huq
      have heb : b = v := leaf_eq_of_prefix hq hb hv (hbu.trans h)
      subst b
      exact h.eq_of_length_le hbu.length_le
  · rcases hv with hv | hv
    · obtain ⟨a, ha, hau⟩ := hup
      have hea : a = v := leaf_eq_of_prefix hp ha hv (hau.trans h)
      subst a
      exact h.eq_of_length_le hau.length_le
    · exact leaf_eq_of_prefix hq hu hv h

private theorem commonLeaves_covers_left {p q : RawCondition} (h : RawCompatible p q) :
    ∀ u ∈ p, ∃ w ∈ commonLeaves p q, u <+: w := by
  intro u hu
  obtain ⟨v, hv, huv | hvu⟩ := h.1 u hu
  · exact ⟨v, mem_commonLeaves.mpr ⟨Or.inr hv, ⟨u, hu, huv⟩,
      ⟨v, hv, List.prefix_rfl⟩⟩, huv⟩
  · exact ⟨u, mem_commonLeaves.mpr ⟨Or.inl hu, ⟨u, hu, List.prefix_rfl⟩,
      ⟨v, hv, hvu⟩⟩, List.prefix_rfl⟩

private theorem commonLeaves_covers_right {p q : RawCondition} (h : RawCompatible p q) :
    ∀ v ∈ q, ∃ w ∈ commonLeaves p q, v <+: w := by
  intro v hv
  obtain ⟨u, hu, huv | hvu⟩ := h.2 v hv
  · exact ⟨v, mem_commonLeaves.mpr ⟨Or.inr hv, ⟨u, hu, huv⟩,
      ⟨v, hv, List.prefix_rfl⟩⟩, List.prefix_rfl⟩
  · exact ⟨u, mem_commonLeaves.mpr ⟨Or.inl hu, ⟨u, hu, List.prefix_rfl⟩,
      ⟨v, hv, hvu⟩⟩, hvu⟩

theorem commonLeaves_valid {p q : RawCondition} (hp : Valid p) (hq : Valid q)
    (h : RawCompatible p q) : Valid (commonLeaves p q) := by
  constructor
  · obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil p hp.1
    obtain ⟨w, hw, _⟩ := commonLeaves_covers_left h u hu
    intro he
    simp [he] at hw
  · apply (List.nodup_dedup _).imp_of_mem
    intro u v hu hv hne
    exact ⟨fun huv => hne (common_eq_of_prefix hp hq hu hv huv),
      fun hvu => hne (common_eq_of_prefix hp hq hv hu hvu).symm⟩

/-- An actual finite common refiner, retaining every leaf of both inputs. -/
def commonRefiner (p q : FusionCondition) (h : RawCompatible p.leaves q.leaves) :
    FusionCondition := ⟨commonLeaves p.leaves q.leaves, commonLeaves_valid p.valid q.valid h⟩

theorem commonRefiner_refines (p q : FusionCondition) (h : RawCompatible p.leaves q.leaves) :
    Refines (commonRefiner p q h) p ∧ Refines (commonRefiner p q h) q := by
  exact ⟨⟨fun _ hw => (mem_commonLeaves.mp hw).2.1, commonLeaves_covers_left h⟩,
    ⟨fun _ hw => (mem_commonLeaves.mp hw).2.2, commonLeaves_covers_right h⟩⟩

/-- Compatibility has exactly the finite two-sided comparability criterion. -/
theorem compatible_iff_rawCompatible (p q : FusionCondition) :
    Compatible p q ↔ RawCompatible p.leaves q.leaves := by
  constructor
  · rintro ⟨r, hrp, hrq⟩
    constructor
    · intro u hu
      obtain ⟨w, hw, huw⟩ := hrp.2 u hu
      obtain ⟨v, hv, hvw⟩ := hrq.1 w hw
      exact ⟨v, hv, List.prefix_or_prefix_of_prefix huw hvw⟩
    · intro v hv
      obtain ⟨w, hw, hvw⟩ := hrq.2 v hv
      obtain ⟨u, hu, huw⟩ := hrp.1 w hw
      exact ⟨u, hu, List.prefix_or_prefix_of_prefix huw hvw⟩
  · intro h
    exact ⟨commonRefiner p q h, commonRefiner_refines p q h⟩


/-- No validity certificates or infinite oracles occur in this finite test. -/
theorem primrec_rawCompatible : PrimrecRel RawCompatible := by
  have hc : PrimrecRel (fun u v : List Bool => u <+: v ∨ v <+: u) :=
    Primrec.list_prefix.or Primrec.list_prefix.swap
  exact hc.swap.exists_mem_list.swap.forall_mem_list.and
    hc.exists_mem_list.swap.forall_mem_list.swap

def compatibleBool (pq : RawCondition × RawCondition) : Bool :=
  decide (RawCompatible pq.1 pq.2)

theorem primrec_compatibleBool : Primrec compatibleBool :=
  primrec_rawCompatible.decide


@[simp] theorem compatibleBool_eq_true (p q : FusionCondition) :
    compatibleBool (p.leaves, q.leaves) = true ↔ Compatible p q := by
  simp only [compatibleBool, decide_eq_true_eq, compatible_iff_rawCompatible]

end TuringJump.Coding.PerfectFusion
