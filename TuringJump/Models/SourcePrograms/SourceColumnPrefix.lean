module

public import TuringJump.Models.Reservoir.RawColumnEmbedding
public import TuringJump.Models.IndexedCohen.ColumnCollapse

/-! A finite program cylinder can be fixed in the original source before any
later hull is chosen. Every later collapse preserves that exact word. -/

@[expose] public section
namespace TuringJump.Models.IndexedCohen.Coding
open FirstOrder ReservoirRawColumnEmbedding

/-- Every prescribed source bit reflects exactly, so the same finite word
extends every moved column projection. Both Boolean values are preserved. -/
theorem initialWordGraph_le_columnProjection_of_collapse
    {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
    (hn : ∀ n, finiteOrdinal n ∈ S) (I : S) (j : ℕ ↪ I.val.value)
    (hj : ∀ n, SetUniverse.mk (j n).val ∈ S)
    (q : S) (p : Condition I.val.value) (hp : q.val.value = code p)
    (r : Condition (collapseElement e I)) (hr : code r = collapseElement e q)
    (w : List Bool) (hw : initialWordGraph w ≤ columnProjection j p) :
    initialWordGraph w ≤ columnProjection (collapsedColumnEmbedding e I j hj) r := by
  apply Condition.le_iff.mpr
  intro n b hb
  have hrb := (mem_columnProjection _ r n b).mp hb
  have he : ZFSet.pair (collapsedColumnEmbedding e I j hj n).val (bitCode b) ∈ collapseElement e q := by
    rw [← hr]
    exact (entryCode_mem_code (p := r) (x := (collapsedColumnEmbedding e I j hj n,b))).mpr hrb
  have hs := (pair_collapsedColumnEmbedding_mem_iff e I j hj hn q n b).mp he
  rw [hp] at hs
  have hpb := (entryCode_mem_code (p := p) (x := (j n,b))).mp hs
  exact hw ((mem_columnProjection j p n b).mpr hpb)

/-- Choose the source cylinder first. This one word works in every later
suitable hull, with no dependency on a later real, enumeration or generic. -/
theorem exists_column_prefix_uniform_collapse (K : ZFSet) (j : ℕ ↪ K) (p : Condition K) :
    ∃ w : List Bool, initialWordGraph w ≤ columnProjection j p ∧
      ∀ {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)
        (_hn : ∀ n, finiteOrdinal n ∈ S) (hK : SetUniverse.mk K ∈ S)
        (hj : ∀ n, SetUniverse.mk (j n).val ∈ S)
        (q : S) (_hq : q.val.value = code p)
        (r : Condition (collapseElement e (⟨⟨K⟩,hK⟩ : S))),
        code r = collapseElement e q →
        initialWordGraph w ≤ columnProjection
          (collapsedColumnEmbedding e ⟨⟨K⟩,hK⟩ j hj) r := by
  obtain ⟨w,hw⟩ := exists_initialWordGraph_le (columnProjection j p)
  refine ⟨w,hw,?_⟩
  intro S e hn hK hj q hq r hr
  exact initialWordGraph_le_columnProjection_of_collapse e hn ⟨⟨K⟩,hK⟩ j hj q p hq r hr w hw

end TuringJump.Models.IndexedCohen.Coding
