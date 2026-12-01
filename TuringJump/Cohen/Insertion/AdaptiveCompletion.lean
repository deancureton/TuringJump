module

public import TuringJump.Cohen.Insertion.AdaptiveResidual

/-! Actual finite image density for insertion with any fixed source.
Both target words are extended constructively; there is no genericity premise
and no assumption that the target pair is already an image. -/

@[expose] public section
namespace TuringJump.CohenInsertion.AdaptiveResidual

/-- Consume a prescribed residual word by supplying eligible output bits. -/
theorem exists_decode_residual (Y : ℕ → Bool) (r : List Bool) (k : ℕ) :
    ∃ w m f : List Bool, Legal m f ∧ decode Y k w r = some (m,f,[]) := by
  induction r generalizing k with
  | nil => exact ⟨[],[],[],rfl,rfl⟩
  | cons b r ih =>
    cases b with
    | true =>
      obtain ⟨w,m,f,hl,hd⟩ := ih (k+1)
      exact ⟨Y k :: w,true :: m,f,hl,by simp [decode,hd]⟩
    | false =>
      obtain ⟨w,m,f,hl,hd⟩ := ih k
      refine ⟨Y k :: w,false :: m,Y k :: f,?_,by simp [decode,hd]⟩
      simpa only [Legal,zeros,List.length_cons] using congrArg Nat.succ hl

/-- Every arbitrary output/residual cylinder has an actual legal image
extension. The original source and starting rank are wholly unrestricted. -/
theorem exists_decode_completion (Y : ℕ → Bool) (w0 r0 : List Bool) (k : ℕ) :
    ∃ w r m f : List Bool,
      w0 <+: w ∧ r0 <+: r ∧ Legal m f ∧
        decode Y k w r = some (m,f,[]) := by
  induction w0 generalizing r0 k with
  | nil =>
    obtain ⟨w,m,f,hl,hd⟩ := exists_decode_residual Y r0 k
    exact ⟨w,r0,m,f,by simp,by simp,hl,hd⟩
  | cons a w0 ih =>
    by_cases ha : a = Y k
    · cases r0 with
      | nil =>
        obtain ⟨w,r,m,f,hw,_,hl,hd⟩ := ih [] k
        refine ⟨a :: w,false :: r,false :: m,a :: f,?_,by simp,?_,?_⟩
        · exact List.cons_prefix_cons.mpr ⟨rfl,hw⟩
        · simpa only [Legal,zeros,List.length_cons] using congrArg Nat.succ hl
        · simp [decode,ha,hd]
      | cons b r0 =>
        cases b with
        | true =>
          obtain ⟨w,r,m,f,hw,hr,hl,hd⟩ := ih r0 (k+1)
          refine ⟨a :: w,true :: r,true :: m,f,?_,?_,hl,?_⟩
          · exact List.cons_prefix_cons.mpr ⟨rfl,hw⟩
          · exact List.cons_prefix_cons.mpr ⟨rfl,hr⟩
          · simp [decode,ha,hd]
        | false =>
          obtain ⟨w,r,m,f,hw,hr,hl,hd⟩ := ih r0 k
          refine ⟨a :: w,false :: r,false :: m,a :: f,?_,?_,?_,?_⟩
          · exact List.cons_prefix_cons.mpr ⟨rfl,hw⟩
          · exact List.cons_prefix_cons.mpr ⟨rfl,hr⟩
          · simpa only [Legal,zeros,List.length_cons] using congrArg Nat.succ hl
          · simp [decode,ha,hd]
    · obtain ⟨w,r,m,f,hw,hr,hl,hd⟩ := ih r0 k
      refine ⟨a :: w,r,false :: m,a :: f,?_,hr,?_,?_⟩
      · exact List.cons_prefix_cons.mpr ⟨rfl,hw⟩
      · simpa only [Legal,zeros,List.length_cons] using congrArg Nat.succ hl
      · simp [decode,ha,hd]

/-- The actual target subtype is dense in all independent word-pair cylinders. -/
theorem targetConditions_dense (Y : ℕ → Bool) (w0 r0 : List Bool) :
    ∃ p : TargetCondition Y, w0 <+: p.val.1 ∧ r0 <+: p.val.2 := by
  obtain ⟨w,r,m,f,hw,hr,_,hd⟩ := exists_decode_completion Y w0 r0 0
  exact ⟨⟨(w,r),m,f,hd⟩,hw,hr⟩


end TuringJump.CohenInsertion.AdaptiveResidual
