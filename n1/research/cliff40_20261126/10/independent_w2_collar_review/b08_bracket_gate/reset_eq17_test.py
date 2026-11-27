from reset_eq17_gate import *
I=lambda s:[s,s]
scope=dict(head=HEAD,lean=LEAN,history='synthetic',stage='synthetic',template='synthetic',mass_interval=['-1/10000','0'])
st=dict(side=16,volume=65536,marked_links=32768,price_over_h2='16384',h=I('1/128'))
v=dict(native_stripe=st,base=I('1'),target='2',dial=['-3','2'],leg=I('1'),beta_noise=I('1/2'),penalty=I('1'),clip_direct=I('1'),background=I('1/8'),activity_target=I('1/4'),activity_lower=I('1/4'),contrast_lower=I('1/8'),activity_slope='-1/4',continuity='verified-on-entire-dial')
def run(v, supply=True):
 d={k:dict(value=x,receipt='proof-'+k) for k,x in v.items()}
 trust={p['receipt']:dict(kind=k,scope=dg(scope),result=dg(p['value'])) for k,p in d.items()} if supply else {}
 return check(dict(scope=scope,fields=d),trust)
good=run(v);assert good['status'].startswith('ONE_SIDED') and good['negative_upper']=='-7/4' and good['eq17_positive_lower']=='15/8'
case=[(v,False,'receipt'),({k:x for k,x in v.items() if k!='background'},True,'never impute'),(dict(v,activity_lower=I('4')),True,'negative margin'),(dict(v,target='1',leg=['1','3'],beta_noise=I('2'),background=I('2'),activity_target=I('0'),dial=['-5','2']),True,'strict positive')]
print(good)
for x,s,w in case:
 got=run(x,s);print(got);assert got['status']=='BLOCKED' and w in got['reason']
