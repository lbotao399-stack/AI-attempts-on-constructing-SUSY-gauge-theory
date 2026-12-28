// Exact finite incidence sensitivity of the actual Hessian target h_E
// to one admissible repeated-face quartic path-tensor direction R4.
// This tests an algebraic functional, NOT an altered physical action.
const unit=i=>Array.from({length:4},(_,j)=>Number(i===j)),addv=(x,y)=>x.map((v,i)=>v+y[i]),neg=x=>x.map(v=>-v);
const key=(x,i)=>i+":"+x.join(",");
function plaquette(x,i,j){return [[key(x,i),1n],[key(addv(x,unit(i)),j),1n],[key(addv(x,unit(j)),i),-1n],[key(x,j),-1n]]}
const add=(m,entry,sign=1n)=>{for(let [k,v] of entry)m.set(k,(m.get(k)||0n)+sign*v);return m};
function clover4(i,j){let m=new Map;for(let a of [-1,0])for(let b of [-1,0]){let x=[0,0,0,0];x[i]=a;x[j]=b;add(m,plaquette(x,i,j))}return m}
const L14=add(clover4(0,1),clover4(2,3)),L24=add(clover4(0,2),clover4(1,3),-1n);
function dot(m,row){return row.reduce((s,[k,v])=>s+(m.get(k)||0n)*v,0n)}
let total=0n;
for(let [i,j] of [[0,1],[2,3]]){
 let a=0n,b=0n;const ha=new Map,hb=new Map;
 // Every source edge is in this box; outside cannot have an overlap.
 for(let x0=-3;x0<=3;x0++)for(let x1=-3;x1<=3;x1++)for(let x2=-3;x2<=3;x2++)for(let x3=-3;x3<=3;x3++){
  let d=plaquette([x0,x1,x2,x3],i,j),u=dot(L14,d),v=dot(L24,d);
  a+=u*u;b+=v*v;
  if(u)ha.set(String(u),(ha.get(String(u))||0)+1);
  if(v)hb.set(String(v),(hb.get(String(v))||0)+1);
 }
 if(a!==24n||b!==16n)throw Error("incidence overlap");
 console.log("plane",i,j,"scaled squared sums",String(a),String(b),"signed hist",JSON.stringify([...ha]),JSON.stringify([...hb]));
 total+=a-b;
}
// 40 × external original color |B_b|²=1/4 × scaled incidence norm /16.
const numerator=40n*total,denominator=4n*16n;
if(numerator!==10n*denominator)throw Error("quartic sensitivity");
console.log("PASS exact h_E[R4]=",String(numerator/denominator));
