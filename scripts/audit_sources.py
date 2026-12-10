#!/usr/bin/env python3
"""Audit every submitted Lean source, the trust boundary and clean layout."""
from pathlib import Path
import re,json,hashlib,os,sys
root=Path(__file__).resolve().parents[1]
runtime={'.lake','.git','.tmp','.cache','__pycache__'}
strict='--require-clean' in sys.argv
source=[];failures=[]
if strict:
 for name in runtime-{'.git'}:
  if (root/name).exists():failures.append('runtime directory in upload folder: '+name)
for directory,subdirectories,names in os.walk(root):
 subdirectories[:]=[n for n in subdirectories if n not in runtime]
 for name in names:
  p=Path(directory)/name;rel=p.relative_to(root).as_posix()
  if p.is_symlink():failures.append(rel+': source symlink')
  if p.suffix.lower() in {'.pdf','.tex','.bib','.aux','.bbl','.blg','.synctex','.olean','.ilean','.ir','.zip','.ndjson','.pyc'}:failures.append(rel+': manuscript, archive or build artifact')
  if p.suffix!='.lean':continue
  s=p.read_text(encoding='utf-8-sig');out=[];i=0;depth=0
  while i<len(s):
   if s.startswith('/-',i):depth+=1;i+=2
   elif depth and s.startswith('-/',i):depth-=1;i+=2
   elif depth:out.append('\n' if s[i]=='\n' else ' ');i+=1
   elif s.startswith('--',i):
    j=s.find('\n',i);i=len(s) if j<0 else j
   else:out.append(s[i]);i+=1
  code=''.join(out)
  if not code.lstrip().startswith('module'):failures.append(rel+': missing module header')
  if len(s.splitlines())>10000:failures.append(rel+': over10000 lines')
  holes=len(re.findall(r'\b(?:sorry|admit|sorryAx)\b',code))
  if rel!='Challenge.lean' and holes:failures.append(rel+': proof hole')
  if re.search(r'\b(?:axiom|native_decide|ofReduceBool|ofReduceNat|implemented_by|unsafe)\b',code):failures.append(rel+': custom axiom or native trust')
  source.append({'file':rel,'lines':len(s.splitlines()),'statement_holes':holes,'sha256':hashlib.sha256(p.read_bytes()).hexdigest()})
config=json.loads((root/'comparator.json').read_text(encoding='utf-8-sig'))
allowed={'propext','Classical.choice','Quot.sound'}
if set(config['permitted_axioms'])-allowed:failures.append('forbidden permitted axiom')
def reports(text):return re.findall(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]",text)
rows=reports((root/'verification/axioms.log').read_text(encoding='utf-8'))
for name,axioms in rows:
 if {a.strip() for a in axioms.split(',') if a.strip()}-allowed:failures.append(name+': forbidden transitive axiom')
if len(rows)!=52 or {name for name,_ in rows}!=set(config['theorem_names']):failures.append('selected axiom reports do not match all52 compared theorems')
extra_names={
 'perturbation_block_mass_exact','continuumPerturbation_block_integral','continuumBackground_block_squared_integral',
 'discretePerturbation_eVariationOn','cappedDiscretePerturbation_eVariationOn','cappedDiscretePerturbation_variation_tendsto_zero',
 'discretePerturbation_absolute_increment_sum','cappedDiscretePerturbation_absolute_increment_sum'}
extra={name:axioms for name,axioms in reports((root/'verification/lake-build.log').read_text(encoding='utf-8')) if name in {'ACInstability.'+n for n in extra_names}}
if len(extra)!=8:failures.append('missing additional block/variation axiom reports')
for name,axioms in extra.items():
 if {a.strip() for a in axioms.split(',') if a.strip()}-allowed:failures.append(name+': forbidden additional transitive axiom')
c=root/'Challenge.lean'
if len(c.read_bytes())>102400 or len(c.read_text(encoding='utf-8').splitlines())>1000:failures.append('Challenge hard size limit')
result={'scope':'All52 selected statements and additional literal block/variation identities; see RESULTS.md','sources':sorted(source,key=lambda x:x['file']),'axiom_report_count':len(rows),'compared_theorem_count':len(config['theorem_names']),'paper_claims_axiom_report_count':len(extra),'clean_upload_required':strict,'failures':failures,'passed':not failures}
print(json.dumps(result,indent=2));raise SystemExit(bool(failures))
