import assert from 'node:assert/strict';
let count=0; const eq=(x,y)=>{assert.equal(x,y);count++;};const ok=x=>{assert.ok(x);count++;};
const key=(v)=>v.join(","),z=[0,0,0],unit=()=>new Map([[key(z),1n]]);
const mono=(v,c)=>new Map([[key(v),BigInt(c)]]),padd=(a,b)=>{const m=new Map(a);for(const [k,v] of b){const w=(m.get(k)||0n)+v;if(w)m.set(k,w);else m.delete(k);}return m;};
const scl=(a,c)=>new Map([...a].filter(()=>c!==0n).map(([k,v])=>[k,v*c]));
const exp=k=>k.split(",").map(Number);
function pm(a,b){let m=new Map;for(const [k,c] of a)for(const [l,d] of b)m=padd(m,mono(exp(k).map((v,i)=>v+exp(l)[i]),c*d)); return m;}
const pow=(p,n)=>{let q=unit();for(let j=0;j<n;j++)q=pm(q,p);return q;};
const ax=j=>z.map((_,k)=>k===j?1:0);
const sq=z.reduce((p,_,j)=>padd(p,mono(ax(j).map(x=>2*x),1)),new Map), den=padd(unit(),sq), nums=[padd(unit(),scl(sq,-1n)),...z.map((_,j)=>mono(ax(j),2))];
const norm=p=>[...p.values()].reduce((a,b)=>a+(b<0n?-b:b),0n);
const pe=(p,x,d)=>[...p].reduce((out,[k,v])=>{const a=exp(k);return out+v*a.reduce((s,j,i)=>s*x[i]**BigInt(j),1n)*d**BigInt(20-a.reduce((s,j)=>s+j,0));},0n);
eq(padd(nums.reduce((p,q)=>padd(p,pm(q,q)),new Map),scl(pm(den,den),-1n)).size,0);
for(let d=1;d<=7;d++)for(let a=0;a<=d;a++)for(let b=0;b<=d-a;b++)for(let c=0;c<=d-a-b;c++){
 const p=[a,b,c,d-a-b-c].reduce((v,deg,j)=>pm(v,pow(nums[j],deg)),unit()),n=norm(p);
 for(const [k] of p)ok(exp(k).reduce((s,j)=>s+j,0)<=2*d);
 for(const x0 of [[1,2,-1],[1,1,1],[4,6,5],[100,1,-1],[0,0,0]]){
  const x=x0.map(BigInt),u=7n,D=pe(den,x,u),P=pe(p,x,u);const ab=P<0n?-P:P;
  ok(ab*u**BigInt(20*(d-1))<=n*D**BigInt(d));
  eq(P,[a,b,c,d-a-b-c].reduce((v,deg,j)=>v*pe(nums[j],x,u)**BigInt(deg),1n)/u**BigInt(20*(d-1)));
  const p2=new Map([...p].map(([k,v])=>[k,v*2n**BigInt(exp(k).reduce((s,j)=>s+j,0))]));
  ok(norm(p2)<=2n**BigInt(2*d)*n);
 }
}
for(let d=1;d<=8;d++){
 const base=padd(den,scl(nums[0],-1n)),p=pow(base,d);
 ok([...p.keys()].every(k=>exp(k).reduce((a,b)=>a+b,0)===2*d));
 eq(norm(p),6n**BigInt(d));
}
console.log({checks:count});
