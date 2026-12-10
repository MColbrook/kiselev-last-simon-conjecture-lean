#!/usr/bin/env python3
from pathlib import Path
import json,yaml,jsonschema,importlib.metadata
root=Path(__file__).resolve().parents[1]
class UniqueSafeLoader(yaml.SafeLoader): pass
def mapping(loader,node,deep=False):
    result={}
    for key,value in node.value:
        if key.tag=='tag:yaml.org,2002:merge': raise ValueError('YAML merge key forbidden')
        k=loader.construct_object(key,deep=deep)
        if k in result: raise ValueError('duplicate YAML key: '+str(k))
        result[k]=loader.construct_object(value,deep=deep)
    return result
UniqueSafeLoader.add_constructor(yaml.resolver.BaseResolver.DEFAULT_MAPPING_TAG,mapping)
schema=json.loads((root/'schema'/'formalization.v0.4.schema.json').read_text())
data=yaml.load((root/'formalization.yaml').read_text(encoding='utf-8-sig'),Loader=UniqueSafeLoader)
jsonschema.validate(data,schema)
assert data['project']['name']=='Counterexamples to the Kiselev–Last–Simon Conjecture for General Backgrounds'
assert data['project']['authors']==['Matthew J. Colbrook']
assert data['project']['responsible_maintainers']==['Matthew J. Colbrook']
assert data['status']['sorry_count']==0
assert set(data['status']['axioms'])=={'propext','Classical.choice','Quot.sound'}
print('FORMALIZATION_SCHEMA=PASS')
print('PROJECT_TITLE_AND_SOLE_AUTHOR=PASS')
print('PyYAML='+yaml.__version__)
print('jsonschema='+importlib.metadata.version('jsonschema'))
print('SCOPE='+str(data.get('status',{}).get('scope','not specified')))

