/-
 - Created in 2025 by Gaëtan Serré
-/

import VersoManual

import KernelHomManual.Front

open Verso.Genre.Manual Verso.Output.Html

def extraHead : Array Verso.Output.Html := #[
    html%{<link rel="icon" type="image/x-icon" href="static/favicon.svg"/>},
    html%{<link rel="stylesheet" href="static/style.css"/>},
    html%{<script src="static/scripts.js"></script>},
]

def git := "https://github.com/gaetanserre/KernelHom"

def config : RenderConfig := {
  extraHead := extraHead,
  sourceLink := some git,
  issueLink := some (git ++ "/issues"),
  -- The string diagrams are laid out by Penrose, whose optimizer is compiled to WebAssembly.
  -- The default content security policy of Verso forbids it.
  contentSecurityPolicy := { allowWebAssemblyCompilation := true },
}

def main := manualMain (%doc KernelHomManual.Front) (config := config)
