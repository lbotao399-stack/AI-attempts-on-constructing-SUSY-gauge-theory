// Exact Node replay of raw/connected graded coefficients and hard-block oriented curl paths.
let checks=0;
const ok=(v)=>{if(!v)throw Error("check "+checks);checks++};
const I=n=>Array.from({length:n},(_,j)=>j);
const p=(i,j)=>1<<i|1<<j;
const odd=x=>{let n=0;while(x){n^=x&1;x>>=1;}return n};
function mul(A,B){const R=new Map();for(const [a,x] of A)for(const [b,y] of B){
 if(a&b)continue;let z=0;for(let i=0;i<8;i++)if(a&(1<<i))z^=odd(b&((1<<i)-1));
 const c=a|b;R.set(c,(R.get(c)||0n)+(z?-x*y:x*y));
}return R}
for(let seed=0;seed<18;seed++){
 const E=I(256).map(()=>0n),Z=10n;
 for(let q=0;q<4;q++){
  const w=BigInt(q+1), a=(i,j)=>BigInt(((seed+2)*(i+5)*(j+11)*(q+1)+13*q*i)%37)-18n;
  let r=new Map([[0,1n]]);
  for(let i=0;i<8;i++)for(let j=i+1;j<8;j++)r=mul(r,new Map([[0,1n],[p(i,j),a(i,j)]]));
  for(let i=0;i<8;i++)for(let j=i+1;j<8;j++)for(let k=j+1;k<8;k++)for(let l=k+1;l<8;l++)
   ok((r.get(p(i,j)|p(k,l))||0n)===a(i,j)*a(k,l)-a(i,k)*a(j,l)+a(i,l)*a(j,k));
  for(const [m,v] of r)E[m]+=w*v;
 }
 let s=new Map();
 for(let a=0;a<256;a++){const d=I(8).filter(i=>a&(1<<i)).length;if(!(d%2))s.set(a,d?E[a]*Z**BigInt(d/2-1):1n)}
 for(let i=0;i<8;i++)for(let j=i+1;j<8;j++)s=mul(s,new Map([[0,1n],[p(i,j),-E[p(i,j)]]]));
 for(let i=0;i<8;i++)for(let j=i+1;j<8;j++)for(let k=j+1;k<8;k++)for(let l=k+1;l<8;l++){
  const m=p(i,j)|p(k,l),b=(i,j,k,l)=>E[p(i,j)]*E[p(k,l)];
  ok((s.get(m)||0n)===Z*E[m]-b(i,j,k,l)+b(i,k,j,l)-b(i,l,j,k));
 }
}
const hop=(x,j)=>x.map((v,k)=>v+(j===k?1:0));
const path=x=>x.flatMap((v,i)=>Array(v).fill(i));
const walk=(p,edge)=>p.reduce(([s,x],i)=>[s+edge(x,i),hop(x,i)],[0,[0,0,0,0]])[0];
for(let seed=1;seed<=8;seed++)for(let i=0;i<81;i++)for(let u=0;u<4;u++){
 const x=I(4).map(j=>Math.floor(i/3**j)%3),y=hop(x,u),cross=x[u]===2;
 const edge=(x,j)=>{
  const r=x.map(v=>v%3);
  if(r[j]<2&&r.slice(j+1).every(v=>v===0))return 0;
  if(r[j]===2&&r.every((v,l)=>l===j||!v))return 0;
  return ((seed+3)*(j+7)*x.reduce((a,b)=>13*a+b+1,0))%43-21;
 };
 const old=[...path(x),u];let k=old.length-1,steps=0,total=0;
 const swap=a=>{
  const z=old.slice(0,a).reduce(hop,[0,0,0,0]), i=old[a],j=old[a+1];
  const curl=edge(z,i)+edge(hop(z,i),j)-edge(z,j)-edge(hop(z,j),i),v=walk(old,edge);
  old[a]=j;old[a+1]=i;total+=curl;steps++;
  ok(v-walk(old,edge)===curl);
 };
 while(k&&old[k-1]>u){swap(k-1);k--}
 if(cross)for(let q=k-2;q>0;q--)for(let j=0;j<3;j++)swap(q-1+j);
 const expected=cross?[u,u,u,...path(y.map(v=>v%3))]:path(y);
 ok(old.join()===expected.join()&&steps<=(cross?18:6));
 ok(walk(old,edge)===0&&total===edge(x,u));
}
console.log(checks + ' exact assertions passed');
