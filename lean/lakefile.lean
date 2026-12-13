import Lake
open Lake DSL

package «LeeTangZhangSharp» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib «LeeTangZhangSharp» where
  roots := #[`LeeTangZhangSharp]
