// lambda=2^e, e in {0,1}; energy unit log 2. Gaussian integer traces.
let seed=8123n;function rnd(n){seed=(1664525n*seed+1013904223n)%4294967296n;return Number((seed>>8n)%BigInt(n));}
const e=[1,0,1,0], par=[0,0,1,1], D=4, lam=e.map(k=>1n<<BigInt(k));
const sum=a=>a.reduce((x,y)=>x+y,0n), pow2=n=>1n<<BigInt(n), key=v=>v.join(",");
function check(x,m){if(!x)throw Error(m);}
function ops(n){return Array.from({length:n},()=>{let grade=rnd(2);return Array.from({length:D},(_,i)=>Array.from({length:D},(_,j)=>par[i]=== (par[j]^grade)?BigInt(rnd(3)-1):0n));});}
function coeff(O,x,P){const n=O.length,d=n-1, g=[...x,P-x.reduce((a,b)=>a+b,0)], M=new Map();const I=Array(n).fill(0);function rec(j){if(j<n){for(let k=0;k<D;k++){I[j]=k;rec(j+1);}return;}let c=1n;for(let k=0;k<n;k++)c*=O[k][I[(k+n-1)%n]][I[k]]*lam[I[k]]**BigInt(g[k]);if(c===0n)return;let w=I.slice(0,d).map(i=>e[I[n-1]]-e[i]), k=key(w);M.set(k,(M.get(k)||0n)+c);}rec(0);return M;}
const C=(r=0n,i=0n)=>[BigInt(r),BigInt(i)], add=([a,b],[c,d])=>[a+c,b+d], mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], phase=k=>[C(1),C(0,1),C(-1),C(0,-1)][((k%4)+4)%4];
function mat(A,B){return A.map(row=>Array.from({length:D},(_,j)=>row.reduce((s,v,k)=>add(s,mul(v,B[k][j])),C())));}
function traceImag(O,x,P,t){const n=O.length,g=[...x,P-x.reduce((a,b)=>a+b,0)],b=[...t,-t.reduce((a,b)=>a+b,0)];let M=Array.from({length:D},(_,i)=>Array.from({length:D},(_,j)=>C(i===j?1:0)));for(let k=0;k<n;k++){const A=O[k].map(row=>row.map((v,j)=>mul(C(v*lam[j]**BigInt(g[k])),phase(e[j]*b[k]))));M=mat(M,A);}return M.reduce((s,row,j)=>add(s,row[j]),C());}
function tuples(d,n){if(!d)return [[]];return tuples(d-1,n).flatMap(v=>Array.from({length:n},(_,i)=>[...v,i]));}
let shifts=0,negative=0,signed=0,df=0,physical=0,wrap=0;
for(let z=0;z<240;z++){
 const n=3+rnd(3),d=n-1,O=ops(n),x=Array.from({length:d},()=>1+rnd(3));
 const r=2+rnd(5),P=x.reduce((a,b)=>a+b,0)+r,t=1+rnd(r-1),j=rnd(d);
 const y=x.map((v,k)=>v+(k===j?t:0)),A=coeff(O,x,P),B=coeff(O,y,P);
 let Z=sum(lam.map(l=>l**BigInt(P))),bound=pow2(n)*Z;
 for(const k of new Set([...A.keys(),...B.keys()])){const w=k.split(",").map(Number),a=A.get(k)||0n,b=B.get(k)||0n,m=t*w[j];check(m>=0?a===b*pow2(m):a*pow2(-m)===b,"exact gap shift");shifts++;if(w[j]<0){check((a<0n?-a:a)*pow2(-m)<=bound,"negative frequency bound");negative++;}if(a<0n)signed++;}
 const tau=Array.from({length:d},()=>rnd(4));let V=C();for(const [k,a] of A){const w=k.split(",").map(Number);V=add(V,mul(C(a),phase(-w.reduce((s,v,j)=>s+v*tau[j],0))));}let T=traceImag(O,x,P,tau);check(T[0]===V[0]&&T[1]===V[1],"spectral trace");physical++;
 if(n===3){for(let w of tuples(d,3).map(v=>v.map(i=>i-1))){let v=C();for(let tau of tuples(d,4)){v=add(v,mul(traceImag(O,x,P,tau),phase(w.reduce((s,v,j)=>s+v*tau[j],0))));}check(v[1]===0n&&v[0]===BigInt(4**d)*(A.get(key(w))||0n),"exact DFT coefficient");df++;}}
 check(y.reduce((s,v)=>s+v,0)<P&&P-y.reduce((s,v)=>s+v,0)===r-t,"wrap reserve");wrap++;
}
check(signed>0&&negative>0,"nontrivial signed and negative coefficients");
console.log(`PASS ${shifts} gap-shift, ${negative} negative-frequency bounds, ${signed} negative signed coefficients, ${df} exact DFT, ${physical} direct complex traces, ${wrap} wrap reserves`);
