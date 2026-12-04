import assert from 'node:assert/strict';
const mult = [3,3,4,4];
function *choice(){
 for (const x of [2,4]) for(const y of [2,4])yield [3,3,x,y];
}
const forest=(ed,a,b)=>{
 const labels=[0,1,2,3];const p=[...labels];
 const find=i=>p[i]===i?i:find(p[i]);
 for(const i of [a,b]){const [u,v]=ed[i],s=find(u),t=find(v);if(s===t)return false;p[s]=t;}
 return find(0)!==find(1)&&[2,3].every(x=>[find(0),find(1)].includes(find(x)));
};
function path(ed){
 const step=(u,seen)=>{if(u===1)return [];for(let i=0;i<ed.length;i++){
 const [a,b]=ed[i],v=a===u?b:b===u?a:-1;if(v===-1||seen.includes(v))continue;
 const q=step(v,[...seen,v]);if(q)return[i,...q];}return null;};return step(0,[0]);
}
let fixtures=0, checks=0;
for(const deg of choice()){
 const stubs=deg.flatMap((k,j)=>Array(k).fill(j));
 function visit(s,e){
  if(s.length){for(let j=1;j<s.length;j++)if(s[0]!==s[j])visit([...s.slice(1,j),...s.slice(j+1)],[...e,[s[0],s[j]]]);return;}
  const p=path(e);if(!p)return;
  const seen=new Set([0]);for(let j=0;j<4;j++)for(const [u,v] of e){if(seen.has(u))seen.add(v);if(seen.has(v))seen.add(u);}
  if(seen.size!==4)return;
  assert.ok(p.length<=3&&e.length>=5);checks++;
  for(const k of p){const d=e.filter((_,i)=>i!==k);let found=false;
   for(let i=0;i<d.length;i++)for(let j=i+1;j<d.length;j++)found||=forest(d,i,j);
   assert.ok(found);checks++;
  }fixtures++;
 }visit(stubs,[]);
}
// Exact cyclic packing with integer rounded-up decay: row and forest elimination.
for(let J=2;J<=24;J++)for(let g=1;g<=15;g++){
 const N=J*g, Q=10n**15n;
 const d=(i,j)=>{const v=Math.abs(i-j)*g;return Math.min(v,N-v);};
 const W=(i,j)=>i===j?0n:(Q+BigInt(1+d(i,j))**3n-1n)/(BigInt(1+d(i,j))**3n);
 for(let i=0;i<J;i++){let R=0n;for(let j=0;j<J;j++)R+=W(i,j);
  assert.ok((R-BigInt(J))*BigInt(g)**3n<=3n*Q); checks++;
  let T=0n;for(let a=0;a<J;a++)for(let b=0;b<J;b++)T+=W(i,a)*W(a,b);
  assert.equal(T,R*R);checks++;
 }
}
console.log({fixtures,checks});
