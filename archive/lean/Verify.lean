/-
Verify.lean: prints the statements and axioms of the four declarations cited in
"Formal verification and reproducibility" of the existence paper.
Run from this directory, after `lake exe cache get && lake build`:
  lake env lean Verify.lean
Expected: four `#check` statements, and for each `#print axioms` only
[propext, Classical.choice, Quot.sound].
-/
import Pipeline.HuangKernel.KernelIneq
import Pipeline.HuangLemmaU.LemmaU

#check @Pipeline.HuangKernel.kernel_deriv_neg
#check @Pipeline.HuangLemmaU.lemmaU
#check @Pipeline.HuangLemmaU.lemmaU_support
#check @Pipeline.HuangLemmaU.remarkU_support

#print axioms Pipeline.HuangKernel.kernel_deriv_neg
#print axioms Pipeline.HuangLemmaU.lemmaU
#print axioms Pipeline.HuangLemmaU.lemmaU_support
#print axioms Pipeline.HuangLemmaU.remarkU_support
