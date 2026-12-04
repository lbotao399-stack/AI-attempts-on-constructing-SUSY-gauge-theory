
const q=(a,b=1)=>[BigInt(a),BigInt(b)];
const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
const r=(a,b)=>{const g=gcd(a,b);return [a/g,b/g]};
const add=([a,b],[c,d])=>r(a*d+c*b,b*d), sub=([a,b],[c,d])=>r(a*d-c*b,b*d), mul=([a,b],[c,d])=>r(a*c,b*d), div=([a,b],[c,d])=>r(a*d,b*c);
const lt=([a,b],[c,d])=>a*d<c*b, pow=([a,b],n)=>[a**BigInt(n),b**BigInt(n)];
const t=q(5,7);
let l=q(0);for(let k=0;k<20;k++) l=add(l,div(pow(t,2*k+1),q(2*k+1)));
const betaUpper=mul(q(16),add(l,div(pow(t,41),mul(q(41),sub(q(1),pow(t,2))))));l=mul(l,q(16));
if(!lt(q(1433,100),l)||!lt(betaUpper,q(717,50)))throw Error("native beta interval");
const rho=q(1,55);
if(!lt(q(1,56),sub(rho,div(pow(rho,3),q(6)))))throw Error("native cap radius");
const cap=mul(q(2,9),mul(pow(rho,3),add(q(1),q(1,36**4))));
const powers=new Map([[1,q(1,10000)],[4,q(17,100000)],[8,q(9,10000)],[12,q(13,1000)],[16,q(44,100)]]);
const b=q(1433,200);
for(const [d,e] of powers){
 for(let i=1;i<=d;i++){
  let fac=1n;for(let j=2;j<=i;j++)fac*=BigInt(j);
  let v=div(pow(b,i),q(fac)),sum=q(0);
  for(let j=0;j<24;j++){sum=add(sum,v);v=mul(v,div(pow(b,2),q((j+1)*(i+j+1))))}
  const lam=mul(q(100,717*36**4),sum);
  if(!lt(cap,mul(e,lam)))throw Error("projected gap bound fails in band "+d+" mode "+i);
 }
 console.log(d,"relative good cap <",String(e[0])+"/"+String(e[1]));
}

const rho34=q(77,200),cap34=mul(q(2,9),mul(pow(rho34,3),add(q(1),q(1,36**4))));
if(!lt(q(3,8),sub(rho34,div(pow(rho34,3),q(6)))))throw Error("angle bound at 3/4");
let v=b,S=v;for(let j=0;j<23;j++){v=mul(v,div(pow(b,2),q((j+1)*(j+2))));S=add(S,v);}
const lam1=mul(q(100,717*36**4),S);
if(!lt(cap34,mul(q(9,10),lam1)))throw Error("constant channel below 10% possible");
for(let i=29;i<=116;i++){
 const d=q(1,i),u=sub(q(1),mul(q(3,2),d)),rhs=pow(sub(u,q(1,2)),2),
 a=sub(pow(u,2),mul(q(39,2),d)),margin=sub(q(3,4),mul(q(21),d));
 if(!lt(q(0),margin)||JSON.stringify((sub(a,rhs)).map(String))!==JSON.stringify(margin.map(String)))throw Error("optimized coercivity chart");
}
console.log("41 band bounds + 88 coercivity identities + two 3/4 constant-channel checks passed");

{
const Q=10n**34n,M=2000n;
const fd=(a,b)=>a/b,cd=(a,b)=>(a+b-1n)/b;
const iv=(a,b=a)=>[a,b];
const madd=([a,b],[c,d])=>[a+c,b+d];
const mm=([a,b],[c,d])=>[fd(a*c,Q),cd(b*d,Q)];
const ceildiv=(u,d)=>iv(fd(u[0],d),cd(u[1],d));
function sqrt(n){let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const y=(x+n/x)>>1n;if(y>=x)return x;x=y;}}
const uCertified=betaUpper;
function expminus(y){let t=iv(Q),u=iv(Q);for(let k=1n;k<=20n;k++){t=ceildiv(mm(t,y),k);if(k%2n)u=iv(u[0]-t[1],u[1]-t[0]);else u=madd(u,t);}return iv(u[0]-1n,u[1]);} // actual next term < 1/Q.
if(!lt(q(1433407,100000),l)||!lt(uCertified,q(1433408,100000)))throw Error("tight beta enclosure");
if(!lt(pow(q(79,100),2),sub(q(1),pow(q(49,80),2)))||!lt(sub(q(1),pow(q(5,8),2)),pow(q(781,1000),2)))throw Error("rational angular tail endpoints");
const u=expminus(iv(fd(1433407n*Q,100000n*M),cd(1433408n*Q,100000n*M)));
let ex=iv(Q),all=iv(0n),tailA=iv(0n),tailB=iv(0n);
const f=i=>{const z=i*(2n*M-i);if(z===0n)return iv(0n);const t=sqrt((z*Q*Q)/(M*M));return iv(t,t+1n)};
for(let i=0n;i<2n*M;i++){
 const nex=mm(ex,u),a=f(i),b=f(i+1n);
 const bin=iv(mm([nex[0],nex[0]],i<M?a:b)[0],mm([ex[1],ex[1]],i<M?b:a)[1]);
 all=madd(all,bin); if(i>=21n*M/100n&&i<179n*M/100n)tailA=madd(tailA,bin);
 if(i>=219n*M/1000n&&i<1781n*M/1000n)tailB=madd(tailB,bin);
 ex=nex;
}
function ratio(a,b){return a.map((x,i)=>Number(x)/Number(b[1-i]));}
if(tailA[0]*10n<=all[1]||tailB[1]*10n>=all[0])throw Error("native constant 90% transition");
console.log("δ=49/40 inner tail",ratio(tailA,all),"δ=5/4 outer tail",ratio(tailB,all));

}
