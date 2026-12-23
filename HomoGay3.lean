/-
  HomoGay3.lean
  「ホモ ≠ ゲイ予想」形式証明 v3（下北沢ブルバキ派・形式語用論エディション）

  概要：
  語用論の4公理（奪還・他称の侮蔑・中立用語・レジスタ不一致）のみから、
  具体的な数値テーブルへの決め打ちに頼らず抽象モデル上で以下を証明する。
    0. 住み分け必然性補題（語用論空間の濃度下界 |Ctx| ≥ 3）
    1. ホモ ≠ ゲイ定理（シノニム仮説の完全否定）および評価順序反転（攻守交替）
    2. 文脈非依存分類器（ガバガバNGワード規制）の非存在定理
    3. 任意分布下のミニマックス誤判定下界・素朴フィルタ正答率50%定理・不可避の114514損害定理
    4. 語用論的XOR特異点定理（「単語スコア＋場の空気」線形加法モデルの崩壊と交互作用の不可欠性）
    5. 公理系の無矛盾性定理（爆発律によるインチキ証明ではないことのモデル論的保証）
-/

namespace HomoNeqGay

/-- 比較対象となる二大語彙素 -/
inductive Term where
  | homo : Term  -- 「ホモ」：奪還・侮蔑・ネットミームの三重位相を宿す高分散トークン
  | gay  : Term  -- 「ゲイ」：現代日本語における中立・標準的呼称
  deriving DecidableEq, Repr

open Term

/--
抽象語用論アリーナ `PragmaticArena`
真理値表の力技（`decide` 一発の自明な証明）を封じるため、任意の文脈空間 `Ctx` と
語用論的適切性スコア `felicity : Term → Ctx → Int` の上に4公理系として理論を張る。
  * `0 ≤ felicity t c` : 文脈 `c` で語 `t` が語用論的に受容可能（適切・自然）
  * `felicity t c < 0` : 侮蔑的加害、または深刻なレジスタ破壊（空気読めてない）により不適切
-/
structure PragmaticArena (Ctx : Type) where
  /-- 語用論的適切性（Pragmatic Felicity Score） -/
  felicity : Term → Ctx → Int
  /-- 典型文脈1：当事者間の連帯・奪還（Reclamation）文脈 -/
  c_reclaim : Ctx
  /-- 典型文脈2：非当事者による他称・公的言及（Out-group）文脈 -/
  c_outgroup : Ctx
  /-- 典型文脈3：高度に様式化された定型ネットミーム（例のアレ）文脈 -/
  c_meme : Ctx

  /-- 【公理1：奪還の公理（いいよこいよ連帯公理）】
      当事者間の自称・奪還文脈では、`homo` は受容可能であるのみならず、
      よそよそしい標準語 `gay` よりも高い連帯・親密スコアを獲得する。 -/
  ax_reclamation :
    0 ≤ felicity homo c_reclaim ∧
    felicity gay c_reclaim < felicity homo c_reclaim

  /-- 【公理2：他称侮蔑の公理（訴訟も辞さない他称公理）】
      外部からの他称・公的文脈における `homo` は明確な侮蔑語として機能し、
      語用論的適切性は厳密に負（一発アウト）となる。 -/
  ax_outgroup_derogation :
    felicity homo c_outgroup < 0

  /-- 【公理3：中立用語の公理（はっきりわかんだね標準公理）】
      `gay` は他称・公的文脈および当事者文脈の双方において安全な標準語として受容される。 -/
  ax_neutral_term :
    0 ≤ felicity gay c_outgroup ∧
    0 ≤ felicity gay c_reclaim

  /-- 【公理4：レジスタ不一致の公理（定型ミーム空間・空気読め公理）】
      定型ネットスラング文脈では `homo` が定型トークンとして受容される一方、
      生真面目な標準語 `gay` を代入すると定型崩壊（レジスタ不一致）を起こし負評価となる。 -/
  ax_register_mismatch :
    0 ≤ felicity homo c_meme ∧
    felicity gay c_meme < 0

/- =====================================================================
   第1節：住み分けの必然性と「ホモ ≠ ゲイ」基本定理・攻守交替
   ===================================================================== -/

/-- 【補題0：三界分離定理（住み分けは大事はっきりわかんだね）】
    4公理から、奪還文脈・他称文脈・ミーム文脈の3つは互いに相異なることが自動導出される。
    すなわち、いかなる語用論空間 `Ctx` も最低3点以上の濃度を持たねばならない。 -/
theorem three_worlds_distinct {Ctx : Type} (A : PragmaticArena Ctx) :
    A.c_reclaim ≠ A.c_outgroup ∧
    A.c_meme ≠ A.c_outgroup ∧
    A.c_reclaim ≠ A.c_meme := by
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · intro h
    have h1 := A.ax_reclamation.1
    have h2 := A.ax_outgroup_derogation
    rw [h] at h1
    omega
  · intro h
    have h1 := A.ax_register_mismatch.1
    have h2 := A.ax_outgroup_derogation
    rw [h] at h1
    omega
  · intro h
    have h1 := A.ax_neutral_term.2
    have h2 := A.ax_register_mismatch.2
    rw [h] at h1
    omega

/-- 文脈 `c` において語 `t` が炎上・違和感なく受容されること -/
def Acceptable {Ctx : Type} (A : PragmaticArena Ctx) (t : Term) (c : Ctx) : Prop :=
  0 ≤ A.felicity t c

/-- 語用論的同値（シノニム仮説）：すべての文脈で受容可能性が一致すること -/
def PragmaticallyEquiv {Ctx : Type} (A : PragmaticArena Ctx) (t₁ t₂ : Term) : Prop :=
  ∀ c : Ctx, Acceptable A t₁ c ↔ Acceptable A t₂ c

/-- 【主定理：ホモ ≠ ゲイ定理（はっきりわかんだね）】
    スコアの細部を捨象して「OKかNGか」の二値受容性だけを見ても、両語は決して同値にならない。 -/
theorem homo_neq_gay_hakkiri_wakandane {Ctx : Type} (A : PragmaticArena Ctx) :
    ¬ PragmaticallyEquiv A homo gay := by
  intro h_eq
  have h_gay_ok : Acceptable A gay A.c_outgroup := A.ax_neutral_term.1
  have h_homo_ok : Acceptable A homo A.c_outgroup := (h_eq A.c_outgroup).mpr h_gay_ok
  change 0 ≤ A.felicity homo A.c_outgroup at h_homo_ok
  have h_bad := A.ax_outgroup_derogation
  omega

/-- 【定理1：評価順序反転定理（たまげたなぁ攻守交替・上位互換不在定理）】
    `homo` が `gay` を厳密に上回る文脈と、`gay` が `homo` を厳密に上回る文脈が共存する。
    したがって「一方が他方の完全上位互換である」という単調優越仮説は双方向に棄却される。 -/
theorem tamagetana_order_reversal {Ctx : Type} (A : PragmaticArena Ctx) :
    (∃ c₁ : Ctx, ∃ c₂ : Ctx,
      A.felicity gay c₁ < A.felicity homo c₁ ∧
      A.felicity homo c₂ < A.felicity gay c₂) ∧
    (¬ ∀ c : Ctx, A.felicity homo c ≤ A.felicity gay c) ∧
    (¬ ∀ c : Ctx, A.felicity gay c ≤ A.felicity homo c) := by
  refine ⟨⟨A.c_reclaim, ⟨A.c_outgroup, ⟨?_, ?_⟩⟩⟩, ⟨?_, ?_⟩⟩
  · exact A.ax_reclamation.2
  · have h1 := A.ax_outgroup_derogation
    have h2 := A.ax_neutral_term.1
    omega
  · intro h_dom
    have h1 := h_dom A.c_reclaim
    have h2 := A.ax_reclamation.2
    omega
  · intro h_dom
    have h1 := h_dom A.c_outgroup
    have h2 := A.ax_outgroup_derogation
    have h3 := A.ax_neutral_term.1
    omega

/- =====================================================================
   第2節：ガバガバ文脈非依存分類器の非存在とミニマックス誤差下界
   ===================================================================== -/

/-- 文脈を読まず単語の字面だけで判定を下す「文脈非依存分類器」（単純NGワード規制BOT） -/
abbrev ContextFreeClassifier : Type := Term → Bool

/-- 分類器 `f` がサンプル `(t, c)` を正しく判定していること -/
abbrev CorrectlyClassifies {Ctx : Type} (A : PragmaticArena Ctx)
    (f : ContextFreeClassifier) (t : Term) (c : Ctx) : Prop :=
  (f t = true) ↔ Acceptable A t c

/-- 【定理2：文脈非依存分類器の非存在定理（ガバガバNGワード規制絶許定理）】
    文脈を無視するいかなる分類器 `f : Term → Bool` も全問正解は不可能である。
    それどころか、`homo` 単体に対しても `gay` 単体に対しても全方位正解すらできない。 -/
theorem no_context_free_classifier {Ctx : Type} (A : PragmaticArena Ctx)
    (f : ContextFreeClassifier) :
    (¬ ∀ c : Ctx, CorrectlyClassifies A f homo c) ∧
    (¬ ∀ c : Ctx, CorrectlyClassifies A f gay c) ∧
    (¬ ∀ (t : Term) (c : Ctx), CorrectlyClassifies A f t c) := by
  have h_homo : ¬ ∀ c : Ctx, CorrectlyClassifies A f homo c := by
    intro hall
    have h_in_iff : (f homo = true) ↔ Acceptable A homo A.c_reclaim := hall A.c_reclaim
    have h_out_iff : (f homo = true) ↔ Acceptable A homo A.c_outgroup := hall A.c_outgroup
    cases hf : f homo with
    | false =>
      have h_in : f homo = true := h_in_iff.mpr A.ax_reclamation.1
      rw [hf] at h_in
      cases h_in
    | true =>
      have h_out : Acceptable A homo A.c_outgroup := h_out_iff.mp hf
      change 0 ≤ A.felicity homo A.c_outgroup at h_out
      have h_bad := A.ax_outgroup_derogation
      omega
  have h_gay : ¬ ∀ c : Ctx, CorrectlyClassifies A f gay c := by
    intro hall
    have h_out_iff : (f gay = true) ↔ Acceptable A gay A.c_outgroup := hall A.c_outgroup
    have h_meme_iff : (f gay = true) ↔ Acceptable A gay A.c_meme := hall A.c_meme
    cases hf : f gay with
    | false =>
      have h_out : f gay = true := h_out_iff.mpr A.ax_neutral_term.1
      rw [hf] at h_out
      cases h_out
    | true =>
      have h_meme : Acceptable A gay A.c_meme := h_meme_iff.mp hf
      change 0 ≤ A.felicity gay A.c_meme at h_meme
      have h_bad := A.ax_register_mismatch.2
      omega
  refine ⟨h_homo, ⟨h_gay, ?_⟩⟩
  intro hall_all
  exact h_homo (fun c => hall_all homo c)

/-- 単一サンプル `(t, c)` における誤判定インジケータ（正解なら 0、誤爆または見逃しなら 1） -/
def pointError {Ctx : Type} (A : PragmaticArena Ctx)
    (f : ContextFreeClassifier) (t : Term) (c : Ctx) : Nat :=
  if 0 ≤ A.felicity t c then
    match f t with | true => 0 | false => 1
  else
    match f t with | true => 1 | false => 0

theorem pointError_of_nonneg {Ctx : Type} (A : PragmaticArena Ctx)
    (f : ContextFreeClassifier) (t : Term) (c : Ctx)
    (h_pos : 0 ≤ A.felicity t c) :
    pointError A f t c = (match f t with | true => 0 | false => 1) := by
  unfold pointError
  split
  · rfl
  · omega

theorem pointError_of_neg {Ctx : Type} (A : PragmaticArena Ctx)
    (f : ContextFreeClassifier) (t : Term) (c : Ctx)
    (h_neg : A.felicity t c < 0) :
    pointError A f t c = (match f t with | true => 1 | false => 0) := by
  unfold pointError
  split
  · omega
  · rfl

/-- 自然数の最小値（標準ライブラリ版ごとの展開挙動差に依存しない明示定義） -/
def minNat (a b : Nat) : Nat :=
  if a ≤ b then a else b

/-- 任意の重要度・トラフィック重み `w : Term → Ctx → Nat` に対する6典型ペアの重み付き総損失 -/
def canonicalWeightedLoss {Ctx : Type} (A : PragmaticArena Ctx)
    (w : Term → Ctx → Nat) (f : ContextFreeClassifier) : Nat :=
  w homo A.c_reclaim  * pointError A f homo A.c_reclaim +
  w homo A.c_outgroup * pointError A f homo A.c_outgroup +
  w homo A.c_meme     * pointError A f homo A.c_meme +
  w gay  A.c_reclaim  * pointError A f gay  A.c_reclaim +
  w gay  A.c_outgroup * pointError A f gay  A.c_outgroup +
  w gay  A.c_meme     * pointError A f gay  A.c_meme

/-- 【定理3a：重み付きミニマックス誤差下界定理（どう足掻いても誤爆下界定理）】
    任意のトラフィック重み `w` と任意の文脈非依存分類器 `f` に対し、総損失は
      min(奪還誤BAN + ミーム誤BAN, 他称差別見逃し)
    + min(当事者誤BAN + 公的誤BAN, ミーム定型崩壊見逃し)
    を決して下回ることができない。 -/
theorem minimax_weighted_error_lower_bound {Ctx : Type} (A : PragmaticArena Ctx)
    (w : Term → Ctx → Nat) (f : ContextFreeClassifier) :
    minNat (w homo A.c_reclaim + w homo A.c_meme) (w homo A.c_outgroup) +
    minNat (w gay A.c_reclaim + w gay A.c_outgroup) (w gay A.c_meme)
    ≤ canonicalWeightedLoss A w f := by
  unfold canonicalWeightedLoss minNat
  rw [pointError_of_nonneg A f homo A.c_reclaim A.ax_reclamation.1,
      pointError_of_neg    A f homo A.c_outgroup A.ax_outgroup_derogation,
      pointError_of_nonneg A f homo A.c_meme A.ax_register_mismatch.1,
      pointError_of_nonneg A f gay  A.c_reclaim A.ax_neutral_term.2,
      pointError_of_nonneg A f gay  A.c_outgroup A.ax_neutral_term.1,
      pointError_of_neg    A f gay  A.c_meme A.ax_register_mismatch.2]
  cases f homo <;> cases f gay <;> dsimp <;> split <;> split <;> omega

/-- 一様重み（全サンプル重要度 1） -/
def uniformWeights (Ctx : Type) : Term → Ctx → Nat :=
  fun _ _ => 1

/-- 6典型サンプル（2語 × 3文脈）上の一様誤判定数 -/
def uniformErrorCount {Ctx : Type} (A : PragmaticArena Ctx)
    (f : ContextFreeClassifier) : Nat :=
  canonicalWeightedLoss A (uniformWeights Ctx) f

/-- 【定理3b：一様誤差下界定理】
    6典型サンプルに対し、いかなる文脈非依存分類器も最低 2 回（誤答率 1/3 以上）誤判定する。 -/
theorem uniform_error_lower_bound {Ctx : Type} (A : PragmaticArena Ctx)
    (f : ContextFreeClassifier) :
    2 ≤ uniformErrorCount A f := by
  have h := minimax_weighted_error_lower_bound A (uniformWeights Ctx) f
  have h_min :
    minNat (uniformWeights Ctx homo A.c_reclaim + uniformWeights Ctx homo A.c_meme)
           (uniformWeights Ctx homo A.c_outgroup) +
    minNat (uniformWeights Ctx gay A.c_reclaim + uniformWeights Ctx gay A.c_outgroup)
           (uniformWeights Ctx gay A.c_meme) = 2 := rfl
  rw [h_min] at h
  exact h

/-- 世間の素朴なNGワードフィルタ（「ホモは一律NG、ゲイは一律OKにしておけば安全やろ」モデル） -/
def naiveFilter : ContextFreeClassifier
  | homo => false
  | gay  => true

/-- 【定理3c：素朴フィルタ＝コイントス定理（ガバガバ判定の極致）】
    「ホモ＝一律NG、ゲイ＝一律OK」という素朴フィルタは、6典型例のうち実に3例で誤判定を起こす。
    すなわち正答率はちょうど 3/6 = 50% であり、コイン投げと精度が変わらない。 -/
theorem naive_filter_is_coinflip {Ctx : Type} (A : PragmaticArena Ctx) :
    uniformErrorCount A naiveFilter = 3 := by
  unfold uniformErrorCount canonicalWeightedLoss
  rw [pointError_of_nonneg A naiveFilter homo A.c_reclaim A.ax_reclamation.1,
      pointError_of_neg    A naiveFilter homo A.c_outgroup A.ax_outgroup_derogation,
      pointError_of_nonneg A naiveFilter homo A.c_meme A.ax_register_mismatch.1,
      pointError_of_nonneg A naiveFilter gay  A.c_reclaim A.ax_neutral_term.2,
      pointError_of_nonneg A naiveFilter gay  A.c_outgroup A.ax_neutral_term.1,
      pointError_of_neg    A naiveFilter gay  A.c_meme A.ax_register_mismatch.2]
  rfl

/- =====================================================================
   第3節：語用論的XOR特異点（線形Bag-of-Words崩壊と交互作用の勝利）
   ===================================================================== -/

/-- 交互作用項を持たない加法分離モデル（「単語固有スコア」＋「その場の空気バイアス」モデル） -/
structure AdditivePragmaticModel (Ctx : Type) where
  wordScore : Term → Int
  roomBias  : Ctx → Int

/-- 加法モデル `M` が真の受容可能性を過不足なく線形分離できるという仮定 -/
def SeparatesAcceptability {Ctx : Type} (A : PragmaticArena Ctx)
    (M : AdditivePragmaticModel Ctx) : Prop :=
  ∀ (t : Term) (c : Ctx),
    (0 ≤ M.wordScore t + M.roomBias c) ↔ Acceptable A t c

/-- 【定理4：語用論的XOR特異点定理（線形Bag-of-Words粉砕・二つの不等号が衝突して終了定理）】
    「文脈も考慮しました！（場の寛容度バイアス `roomBias(c)` を足すだけ）」という
    いかなる加法・線形モデル（交互作用項なしロジスティック回帰／ナイーブベイズ等）も、
    他称文脈とミーム文脈が張る 2×2 の XOR ねじれ構造を決して分離できない。 -/
theorem linear_bow_xor_collapse {Ctx : Type} (A : PragmaticArena Ctx)
    (M : AdditivePragmaticModel Ctx) :
    ¬ SeparatesAcceptability A M := by
  intro h_sep
  have h_ho : ¬ (0 ≤ M.wordScore homo + M.roomBias A.c_outgroup) := by
    intro h_ge
    have h_acc : Acceptable A homo A.c_outgroup := (h_sep homo A.c_outgroup).mp h_ge
    change 0 ≤ A.felicity homo A.c_outgroup at h_acc
    have h_bad := A.ax_outgroup_derogation
    omega
  have h_gm : ¬ (0 ≤ M.wordScore gay + M.roomBias A.c_meme) := by
    intro h_ge
    have h_acc : Acceptable A gay A.c_meme := (h_sep gay A.c_meme).mp h_ge
    change 0 ≤ A.felicity gay A.c_meme at h_acc
    have h_bad := A.ax_register_mismatch.2
    omega
  have h_go : 0 ≤ M.wordScore gay + M.roomBias A.c_outgroup :=
    (h_sep gay A.c_outgroup).mpr A.ax_neutral_term.1
  have h_hm : 0 ≤ M.wordScore homo + M.roomBias A.c_meme :=
    (h_sep homo A.c_meme).mpr A.ax_register_mismatch.1
  -- 対角和 S = wordScore homo + wordScore gay + roomBias c_outgroup + roomBias c_meme
  -- に対し S < 0 かつ 0 ≤ S が同時に成立し矛盾（Q.E.D. 証明終了）
  omega

/-- 文脈と語彙の組を直接読む2次分類器 `F : Term → Ctx → Bool` の単一サンプル誤差 -/
def contextAwarePointError {Ctx : Type} (A : PragmaticArena Ctx)
    (F : Term → Ctx → Bool) (t : Term) (c : Ctx) : Nat :=
  if 0 ≤ A.felicity t c then
    match F t c with | true => 0 | false => 1
  else
    match F t c with | true => 1 | false => 0

/-- `Term × Ctx` の交互作用を直接評価する「真に空気の読める語用論分類器」 -/
def pragmaticOracle {Ctx : Type} (A : PragmaticArena Ctx) : Term → Ctx → Bool :=
  fun t c => if 0 ≤ A.felicity t c then true else false

private theorem pragmaticOracle_pos {Ctx : Type} (A : PragmaticArena Ctx)
    (t : Term) (c : Ctx) (h : 0 ≤ A.felicity t c) :
    pragmaticOracle A t c = true := by
  unfold pragmaticOracle
  split
  · rfl
  · omega

private theorem pragmaticOracle_neg {Ctx : Type} (A : PragmaticArena Ctx)
    (t : Term) (c : Ctx) (h : ¬ 0 ≤ A.felicity t c) :
    pragmaticOracle A t c = false := by
  unfold pragmaticOracle
  split
  · omega
  · rfl

/-- 【定理5：交互作用モデル完全勝利定理（空気を読めば誤差ゼロ）】
    0次モデル（文脈無視）および1次加法モデル（単語＋場の空気）が不可能である一方、
    `Term × Ctx` の非線形交互作用を観測する分類器ならば全方位で誤差 0 を達成できる。 -/
theorem interaction_achieves_zero_error {Ctx : Type} (A : PragmaticArena Ctx)
    (t : Term) (c : Ctx) :
    contextAwarePointError A (pragmaticOracle A) t c = 0 := by
  by_cases h : 0 ≤ A.felicity t c
  · unfold contextAwarePointError
    rw [pragmaticOracle_pos A t c h]
    dsimp
    split
    · rfl
    · omega
  · unfold contextAwarePointError
    rw [pragmaticOracle_neg A t c h]
    dsimp
    split
    · omega
    · rfl

/- =====================================================================
   第4節：公理系の無矛盾性実証と「不可避の114514損害定理」
   ===================================================================== -/

/-- 無矛盾性実証用の具体的4文脈空間 -/
inductive ConcreteCtx where
  | reclaim    : ConcreteCtx  -- 当事者コミュニティ内の親密な会話
  | outgroup   : ConcreteCtx  -- 外部からの他称・職場・一般社会での言及
  | meme       : ConcreteCtx  -- ニコ動コメント欄・定型ネットミーム空間
  | civicPress : ConcreteCtx  -- 新聞報道・学術論文・行政文書
  deriving DecidableEq, Repr

/-- 具体的な語用論的適切性テーブル（爆発律回避のためのモデル構成） -/
def concreteFelicity : Term → ConcreteCtx → Int
  | homo, .reclaim    =>  810      -- 奪還による強い連帯・親密温度
  | gay,  .reclaim    =>  114      -- 受容可能だがややフォーマルでよそよそしい
  | homo, .outgroup   => -364364   -- 明確な他称侮蔑表現（訴訟も辞さない）
  | gay,  .outgroup   =>  514      -- 標準的・中立的で適切な呼称
  | homo, .meme       =>  114514   -- 定型ミーム文脈における完全一致トークン
  | gay,  .meme       => -810      -- 定型破壊（「そこはゲイじゃなくてホモだろ」現象）
  | homo, .civicPress => -114514   -- 報道・公文書では放送事故レベルで不適切
  | gay,  .civicPress =>  810      -- 報道・公文書における正式な標準呼称

/-- 4公理をすべて満たす具体的モデルのインスタンス -/
def concreteArena : PragmaticArena ConcreteCtx where
  felicity := concreteFelicity
  c_reclaim := .reclaim
  c_outgroup := .outgroup
  c_meme := .meme
  ax_reclamation := ⟨by decide, by decide⟩
  ax_outgroup_derogation := by decide
  ax_neutral_term := ⟨by decide, by decide⟩
  ax_register_mismatch := ⟨by decide, by decide⟩

/-- 【定理6：公理系の無矛盾性定理（爆発律ガバ証明疑惑の完全払拭）】
    4公理を同時に満たすモデルが実在するため、本理論の諸定理は空虚な真（Ex Falso）ではない。 -/
theorem axioms_consistent_no_explosion :
    ∃ (Ctx : Type), Nonempty (PragmaticArena Ctx) :=
  ⟨ConcreteCtx, ⟨concreteArena⟩⟩

/-- SNS・動画サイト混合プラットフォームにおける炎上・誤BANダメージ重み -/
def internetTrafficWeights : Term → ConcreteCtx → Nat
  | homo, .reclaim    => 810     -- 当事者間の日常会話誤BANコスト
  | homo, .outgroup   => 114514  -- 他称差別攻撃の見逃しによる炎上・訴訟コスト
  | homo, .meme       => 364364  -- 定型ミーム大量誤BANによるコメント欄暴動コスト
  | gay,  .reclaim    => 114     -- 当事者標準語の誤BANコスト
  | gay,  .outgroup   => 514     -- 一般報道・日常会話の誤BANコスト
  | gay,  .meme       => 810     -- 定型崩壊見逃しによるミーム空間の冷え込みコスト
  | _,    .civicPress => 1000

/-- 【系：不可避の114514損害定理（どう足掻いても絶望）】
    上記の混合トラフィック下では、どんな文脈非依存MODを導入しても
    総誤判定ダメージは必ず 114514 を厳密に突破する（最小でも 114514 + 628 = 115142）。 -/
theorem inevitable_114514_damage (f : ContextFreeClassifier) :
    114514 < canonicalWeightedLoss concreteArena internetTrafficWeights f := by
  have h := minimax_weighted_error_lower_bound concreteArena internetTrafficWeights f
  have h_min :
    minNat (internetTrafficWeights homo concreteArena.c_reclaim +
            internetTrafficWeights homo concreteArena.c_meme)
           (internetTrafficWeights homo concreteArena.c_outgroup) +
    minNat (internetTrafficWeights gay concreteArena.c_reclaim +
            internetTrafficWeights gay concreteArena.c_outgroup)
           (internetTrafficWeights gay concreteArena.c_meme) = 115142 := rfl
  rw [h_min] at h
  omega

-- `sorryAx` が一切混入していないことの公理監査
#print axioms homo_neq_gay_hakkiri_wakandane
#print axioms tamagetana_order_reversal
#print axioms no_context_free_classifier
#print axioms minimax_weighted_error_lower_bound
#print axioms linear_bow_xor_collapse
#print axioms inevitable_114514_damage

end HomoNeqGay
