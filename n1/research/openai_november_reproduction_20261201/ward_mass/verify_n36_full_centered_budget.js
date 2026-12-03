const Q=10n**110n;
const D=s=>{let [a,b='']=s.split('.');return BigInt(a+b.padEnd(110,'0'));};
const C=(n,d)=>(n+d-1n)/d, mu=(a,b)=>C(a*b,Q), ep=D('.00000000001');
const p=(a,b='0')=>[D(a),D(b)];
const add=(x,y)=>[x[0]+y[0],x[1]+y[1]+mu(ep,x[0]+y[0])];
const mul=(...x)=>x.reduce((a,b)=>[mu(a[0],b[0]),mu(a[1],b[0]+b[1])+mu(a[0],b[1])+mu(ep,mu(a[0],b[0]))]);
const g=p('.0000041','.000000000000005'),u0=p('.0000091','.000000000000008'),
 x=p('2.15','.000000002'),y=p('2.75','.000000002'),as0=p('.474','.00000000011');
const v0=[p('.0000172','.000000000000007'),p('.00000755','.000000000000006'),p('.00000335','.000000000000006')];
const m0=[p('.0000381','.000000000000015'),p('.00001675','.000000000000012'),p('.00000744','.000000000000012')];
const b0=[.1872,.5391,.5391].map(a=>p(String(a),'.00000000012'));
const ef=[D('.000000000000000000000000013'),D('.000000000000000000000000009'),D('.0000000000000000000000000065')];
for(let j=0;j<3;j++){
 const u=add(u0,mul(g,x,as0)),v=add(v0[j],mul(b0[j],y,g)),m=add(add(m0[j],mul(v0[j],x,as0)),mul(b0[j],y,u));
 const b=mul(v,x,g,y,u),tr=mul(y,g,x,g),F=add(b,mul([4n*tr[0],24n*tr[1]+mu(ep,24n*tr[0])],m));
 const spin=mul(p('4'),p('.177'),p('.708'),p('.56'))[0];
 const cubic=C(mu(F[1]+mu(D('.000000041'),F[0]+F[1]),spin),46656n);
 const tau=tr[0],t2=mu(tau,tau),t3=mu(t2,tau);
 const tailPre=mu(m[0],10n*t2+21n*t3)+mu(b[0],5n*tau+16n*t2);
 const tail=C(mu(tailPre,mul(p('4'),p('.708'),p('.708'))[0]),46656n);
 // Additional normalized quadrature budget 1e-28.
 if(cubic+tail+D('.0000000000000000000000000001')>=ef[j])throw Error('spin enclosure');
 console.log(j, Number(cubic)/Number(Q),Number(tail)/Number(Q));
}

// Exact determinant assembly from raw integer midpoint grid, decimal radii,
// and the Ward identity that cancels the shared electric contributions to P.
// All interval endpoints here are in units 10^-37. Products use units 10^-74.
const box=(mid,err)=>[mid-err,mid+err], plus=([a,b],[c,d])=>[a+c,b+d];
const minus=([a,b],[c,d])=>[a-d,b-c], half=([a,b])=>[a/2n-(a<0n&&a%2n!==0n?1n:0n),b/2n+(b>0n&&b%2n!==0n?1n:0n)];
const min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b;
const prod=([a,b],[c,d])=>{let A=[a*c,a*d,b*c,b*d];return [A.reduce(min),A.reduce(max)]};
const err11=130000000001n,err12=90000000001n,err13=65000000001n;
const b= [263426003707n,388238158446n].map(a=>half(box(a,err13)));
const e11=[-4457481836192n,-2608005597296n].map(a=>box(a,err11));
const e13=[792739998619n,431245362668n].map(a=>box(a,err13));
const t=e13.map((a,i)=>half(minus(a,e11[i])));
const c0=plus(box(1956512861699n,err12),box(-658866793804n,err12));
const c1=plus(box(2707472412628n,err12),box(-376062218666n,err12));
const rawP=minus(prod(b[0],t[1]),prod(b[1],t[0])).map(a=>2n*a);
const rawD=minus(prod(minus(c0,c1),minus(t[0],t[1])),prod(plus(c0,c1),plus(t[0],t[1])));
const test=([a,b],lo,hi,scaled)=>{if(a<lo*scaled||b>hi*scaled)throw Error("determinant enclosure");};
test(rawP,-953n,-285n,10n**21n); // 10^-53 in raw units
test(rawD,-1914n,-1351n,10n**22n); // 10^-52 in raw units
console.log("Both full centered conditional determinant intervals are negative");
