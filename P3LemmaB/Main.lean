/- Transfer to the paper's setting, Lemma B, Corollary 2.1. -/
import P3LemmaB.Statement
import P3LemmaB.Core
import P3LemmaB.Transfer

open Finset

namespace P3LemmaB

/-- **Lemma B** (paper §2), in the paper's setting. -/
theorem lemmaB : LemmaBStatement := Transfer.lemmaB_of_core

/-- **Corollary 2.1** (paper §2). -/
theorem corollary21 : Corollary21Statement := Cor.corollary21_of_lemmaB lemmaB

end P3LemmaB
