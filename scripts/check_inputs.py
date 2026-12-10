"""One complete immutable input set for the submitted repository."""
from pathlib import Path
import hashlib,os
ROOT=Path(__file__).resolve().parents[1]
RUNTIME_DIRECTORIES={'.lake','.git','.tmp','.cache','__pycache__'}
GENERATED_OUTPUTS={
 'verification/environment.log','verification/lake-build.log','verification/axioms.log',
 'verification/comparator.log','verification/source-audit.json','verification/metadata.log',
 'verification/run-receipt.json','verification/run-console.log','verification/checked-source-hashes.json',
 'verification/comparator.local.json','verification/FINAL_STATUS.md','verification/final-status.json',
 'verification/final-receipt-check.log','verification/local-receipt-check.log'}
def guarded_inputs():
 files=[]
 for directory,subdirectories,names in os.walk(ROOT):
  subdirectories[:]=[n for n in subdirectories if n not in RUNTIME_DIRECTORIES]
  for name in names:
   p=Path(directory)/name
   if p.relative_to(ROOT).as_posix() not in GENERATED_OUTPUTS and p.suffix!='.pyc':files.append(p)
 return {p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(files)}
