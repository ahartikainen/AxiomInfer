import AxiomInferL4Campaign.Elementary
import AxiomInferL4Campaign.RawTape
import AxiomInferL4Campaign.Residual
import AxiomInferL4Campaign.Resampling

open AxiomInfer.Numerics AxiomInfer.Campaign AxiomInfer.RMHMC AxiomInfer.SMC

#guard (uniformCell 2 3).lo = 3/4
#guard (uniformCell 2 3).hi = 1
#guard (uniformCell 3 0).lo = 0
#guard (uniformCell 3 0).hi = 1/8
#guard (uniformCell 0 0).hi = 1
#guard (sqrtBracket 4 10).isSome
#guard !(sqrtBracket (-1) 10).isSome
#guard (expBox (RatInterval.point 0) 10 1).isSome
#guard (expBox (RatInterval.point 2) 10 3).isSome
#guard (vectorRootBox (fun _ : Fin 1 => 1) (1/2) (fun _ => RatInterval.point 1)).isSome
#guard !(vectorRootBox (fun _ : Fin 1 => 1) 1 (fun _ => RatInterval.point 1)).isSome
#guard (normalizedBox 10 (fun _ : Fin 2 => RatInterval.point 1) 0).isSome
#guard !(normalizedBox 10 (fun _ : Fin 2 => RatInterval.point 0) 0).isSome
