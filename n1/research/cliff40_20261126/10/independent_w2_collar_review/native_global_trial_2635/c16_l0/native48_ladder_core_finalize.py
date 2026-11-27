from decimal import Decimal as D,getcontext
import csv,json
getcontext().prec=40
infile='native48_ladder_core_l0_raw.csv'
Zk=[]
summary=dict(rows=0,max_num_width=D(0),max_k_num_width=D(0),max_value=D(0),max_k=D(0),strict_negative_value=0,strict_positive_value=0)
e,e_k=D('4e-10'),D('5e-8')
coords=['m_t','m_s','a_t','a_s']
with open(infile) as f,open('native48_ladder_core_l0_cert.csv','w') as g:
 r=csv.DictReader(f); h=csv.writer(g)
 h.writerow(coords+['lo','hi','dk_lo','dk_hi'])
 for line in r:
  lo,hi,dlo,dhi=map(D,(line['lo'],line['hi'],line['dk_lo'],line['dk_hi']))
  assert lo<=hi and dlo<=dhi
  summary['rows']+=1
  summary['max_num_width']=max(summary['max_num_width'],hi-lo)
  summary['max_k_num_width']=max(summary['max_k_num_width'],dhi-dlo)
  summary['max_value']=max(summary['max_value'],abs(lo),abs(hi))
  summary['max_k']=max(summary['max_k'],abs(dlo),abs(dhi))
  summary['strict_negative_value']+=hi+e<0
  summary['strict_positive_value']+=lo-e>0
  q=[lo-e,hi+e,dlo-e_k,dhi+e_k]
  h.writerow([line[k] for k in coords]+[str(x) for x in q])
  if summary['rows']==1:
   assert q[0]<=1<=q[1] and q[2]<D('65.09449749478600')<D('65.09449749480051')<q[3]
  if summary['rows'] in (1,2,18,290,307,579):Zk.append([line[k] for k in coords]+[str(x) for x in q])
assert summary['rows']==289*289 and summary['max_value']<D(10000) and summary['max_k']<D(900000)
summary.update(value_pad=str(e),k_pad=str(e_k),entry_transpose=False,actual_native_l0_block=True,common_normalization='true exact N16 RWL00 at k=1',columns_examples=Zk)
print(json.dumps(summary,default=str,indent=2))
