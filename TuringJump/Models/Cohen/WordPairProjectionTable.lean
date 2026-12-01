module

public import TuringJump.Models.Cohen.WordPairGroundEmbedding
public import TuringJump.Models.Cohen.AdaptiveGroundTables

/-! A primitive-recursive edge test for the numerical word-pair projection,
with its interpretation as equality with the projected value. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Models.WordPairCohenProjectionTable
open FirstOrder FirstOrder.Language SetForcing
open IndexedCohen IndexedCohen.Coding CohenInsertion.AdaptiveResidual
open ZFNumericRelationCoding AdaptiveCohenGroundTables ZFPrimitiveOracleGraphs

/-- A total numerical edge test; canonicality is checked separately. -/
def edge (b : Bool) (k n : ℕ) : Prop :=
  (n % 2 = 1 ∧ n / 2 < (readWordPair k).1.length ∧ (readWordPair k).1.getD (n/2) false = b) ∨
  (n % 2 = 0 ∧ n / 2 < (readWordPair k).2.length ∧ (readWordPair k).2.getD (n/2) false = b)


theorem edge_iff (b : Bool) (k n : ℕ) :
    edge b k n ↔ (wordPairGraph (readWordPair k).1 (readWordPair k).2).Mem n b := by
  rw [mem_wordPairGraph]
  have h := Nat.mod_add_div n 2
  have hlt := Nat.mod_lt n (by omega : 0 < 2)
  constructor
  · rintro (⟨he,hi,hb⟩ | ⟨he,hi,hb⟩)
    · exact Or.inl ⟨n/2,hi,by omega,hb⟩
    · exact Or.inr ⟨n/2,hi,by omega,hb⟩
  · rintro (⟨i,hi,he,hb⟩ | ⟨i,hi,he,hb⟩)
    · have heq : n/2 = i := by omega
      exact Or.inl ⟨by omega,heq ▸ hi,heq ▸ hb⟩
    · have heq : n/2 = i := by omega
      exact Or.inr ⟨by omega,heq ▸ hi,heq ▸ hb⟩

theorem primrec_edge (b : Bool) : PrimrecRel (edge b) := by
  have hk : Primrec (fun p : ℕ × ℕ => readWordPair p.1) := primrec_readWordPair.comp Primrec.fst
  have hm := Primrec.fst.comp hk
  have hf := Primrec.snd.comp hk
  have hd : Primrec (fun p : ℕ × ℕ => p.2 / 2) := Primrec.nat_div.comp Primrec.snd (Primrec.const 2)
  have hr : Primrec (fun p : ℕ × ℕ => p.2 % 2) := Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)
  exact ((Primrec.eq.comp hr (Primrec.const 1)).and
    ((Primrec.nat_lt.comp hd (Primrec.list_length.comp hm)).and
      (Primrec.eq.comp ((Primrec.list_getD false).comp hm hd) (Primrec.const b)))).or
    ((Primrec.eq.comp hr (Primrec.const 0)).and
      ((Primrec.nat_lt.comp hd (Primrec.list_length.comp hf)).and
        (Primrec.eq.comp ((Primrec.list_getD false).comp hf hd) (Primrec.const b))))


end TuringJump.Models.WordPairCohenProjectionTable
