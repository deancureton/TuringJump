module

public import TuringJump.Coding.Index.OrderDecision
public import TuringJump.Computability.Enumerable.Projection

/-! Actual relative enumeration of indexed comparisons using only the second jump. Index names may
themselves be selected by one second-jump computation. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding

theorem relativeRE_exists_bool {B : Set ℕ} {P : ℕ × ℕ → Bool}
    (hP : ComputableIn {oracle B} P) : RelativeRE B {a | ∃ n, P (a,n) = true} := by
  have h := (RelativeRE.of_reducible (reducible_bool_relation hP)).exists
  simpa only [setExists,Set.mem_ofPred_eq,Nat.unpair_pair] using h

/-- Keep the final existential comparison witness outside the second-jump
Boolean kernel, instead of spending a third jump to decide it. -/
theorem exists_orderKernel (Y : Set ℕ) :
    ∃ d : ℕ × ℕ → Bool, ComputableIn {oracle (jumpOracle 2 Y)} d ∧
      ∀ e f k, d (Nat.pair e f,k) = true ↔
        ∀ n, ∃ w, orderTest Y (e,(f,(k,(n,w)))) = true := by
  have hu : Primrec (fun p : ℕ × ℕ => p.1.unpair.1) :=
    (Primrec.fst.comp Primrec.unpair).comp .fst
  have hv : Primrec (fun p : ℕ × ℕ => p.1.unpair.2) :=
    (Primrec.snd.comp Primrec.unpair).comp .fst
  have hk := (Primrec.snd.comp Primrec.unpair).comp hu
  have hef := (Primrec.fst.comp Primrec.unpair).comp hu
  have he := (Primrec.fst.comp Primrec.unpair).comp hef
  have hf := (Primrec.snd.comp Primrec.unpair).comp hef
  have hp := he.pair (hf.pair (hk.pair (hv.pair Primrec.snd)))
  obtain ⟨a,ha,hta⟩ := computableIn_jump_exists_bool
    (computableIn_comp_general (computableIn_orderTest Y) hp.computableIn)
  have hpair : Primrec (fun p : ℕ × ℕ => Nat.pair p.1 p.2) := Primrec₂.natPair
  obtain ⟨b,hb,htb⟩ := computableIn_jump_forall_bool
    (computableIn_comp_general ha hpair.computableIn)
  refine ⟨fun p => b (Nat.pair p.1 p.2),
    computableIn_comp_general hb hpair.computableIn,?_⟩
  intro e f k
  simp only [htb,hta,Nat.unpair_pair]

/-- One second-jump program for the index sequence is sufficient. This is stronger and more
precise than separate existence of indices for each real. -/
theorem relativeRE_indexFamily_comparison (Y : Set ℕ) (s : ℕ → ℕ)
    (hs : ComputableIn {oracle (jumpOracle 2 Y)} s)
    (hguard : ∀ m, TotalBinary Y (s m)) (f : ℕ) (hf : TotalBinary Y f) :
    RelativeRE (jumpOracle 2 Y)
      {m | SetReducible (indexedSet Y (s m)) (indexedSet Y f)} := by
  obtain ⟨d,hd,ht⟩ := exists_orderKernel Y
  have hsource := computableIn_comp_general (α := ℕ × ℕ) hs Primrec.fst.computableIn
  have hleft := computableIn_comp_general Primrec₂.natPair.computableIn
    (computableIn_pair_general hsource (Primrec.const f).computableIn)
  have hP := computableIn_comp_general hd
    (computableIn_pair_general hleft Primrec.snd.computableIn)
  have hRE := relativeRE_exists_bool hP
  have heq : {m | ∃ k, d (Nat.pair (s m) f,k) = true} =
      {m | SetReducible (indexedSet Y (s m)) (indexedSet Y f)} := by
    ext m
    simp only [Set.mem_ofPred_eq,ht]
    exact (indexedSet_reducible_iff Y (s m) f (hguard m) hf).symm
  exact heq ▸ hRE

theorem relativeRE_indexFamily_reducible (Y : Set ℕ) (s : ℕ → ℕ)
    (hs : ComputableIn {oracle (jumpOracle 2 Y)} s)
    (hguard : ∀ m, TotalBinary Y (s m)) (C : Set ℕ) (hC : SetReducible C Y) :
    RelativeRE (jumpOracle 2 Y) {m | SetReducible (indexedSet Y (s m)) C} := by
  obtain ⟨f,hf,he⟩ := exists_totalBinary_index hC
  simpa only [he] using relativeRE_indexFamily_comparison Y s hs hguard f hf

/-- Two complementary positive order codes decide the actual original set
using only Y's second jump. All reductions are constructed by enumerations. -/
theorem setReducible_of_complementary_index_cones (Y : Set ℕ) (s : ℕ → ℕ)
    (hs : ComputableIn {oracle (jumpOracle 2 Y)} s) (hguard : ∀ m, TotalBinary Y (s m))
    (C₀ C₁ S : Set ℕ) (h₀ : SetReducible C₀ Y) (h₁ : SetReducible C₁ Y)
    (hcode₀ : ∀ m, SetReducible (indexedSet Y (s m)) C₀ ↔ m ∉ S)
    (hcode₁ : ∀ m, SetReducible (indexedSet Y (s m)) C₁ ↔ m ∈ S) :
    SetReducible S (jumpOracle 2 Y) := by
  have hRE₀ := relativeRE_indexFamily_reducible Y s hs hguard C₀ h₀
  have hRE₁ := relativeRE_indexFamily_reducible Y s hs hguard C₁ h₁
  have he₀ : {m | SetReducible (indexedSet Y (s m)) C₀} = Sᶜ :=
    Set.ext (fun m => hcode₀ m)
  have he₁ : {m | SetReducible (indexedSet Y (s m)) C₁} = S :=
    Set.ext (fun m => hcode₁ m)
  exact setReducible_of_relativeRE_compl (he₁ ▸ hRE₁) (he₀ ▸ hRE₀)

end TuringJump.Coding
