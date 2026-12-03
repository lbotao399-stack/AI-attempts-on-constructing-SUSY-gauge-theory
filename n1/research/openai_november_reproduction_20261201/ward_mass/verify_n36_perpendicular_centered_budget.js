const Q=10n**110n;
const D=s=>{let [a,b='']=s.split('.');return BigInt(a+b.padEnd(110,'0'));};
const C=(n,d)=>(n+d-1n)/d, mu=(a,b)=>C(a*b,Q), ep=D('.00000000001');
const p=(a,b='0')=>[D(a),D(b)];
const add=(x,y)=>[x[0]+y[0],x[1]+y[1]+mu(ep,x[0]+y[0])];
const mul=(...x)=>x.reduce((a,b)=>[mu(a[0],b[0]),mu(a[1],b[0]+b[1])+mu(a[0],b[1])+mu(ep,mu(a[0],b[0]))]);
const g=p('.00000922','.000000000000005'),u0=p('.0000184','.000000000000008'),
 x=p('2.15','.000000002'),y=p('2.75','.000000002'),as0=p('.199','.0000000001');
const v0=[p('.00000768','.000000000000003'),p('.00001532','.000000000000006'),p('.000003375','.000000000000003'),p('.000006744','.000000000000005'),p('.000001496','.000000000000003')];
const m0=[p('.00001532','.000000000000006'),p('.00002840','.000000000000012'),p('.000006744','.000000000000005'),p('.00001338','.000000000000010'),p('.000002992','.000000000000005')];
const b0=[p('.362','.00000000005'),p('.270','.00000000010'),p('.362','.00000000005'),p('.270','.00000000010'),p('.108','.000000000015')];
const ef=['.0000000000000000000000000215','.000000000000000000000000054','.0000000000000000000000000165','.000000000000000000000000035','.000000000000000000000000006'].map(D);
for(let j=0;j<5;j++){
 const z=p(j%2?'.708':'.354');
 const u=add(u0,mul(g,x,as0)),v=add(v0[j],mul(b0[j],y,g)),m=add(add(m0[j],mul(v0[j],x,as0)),mul(b0[j],y,u));
 const b=mul(v,x,g,y,u),tr=mul(y,g,x,g),F=add(b,mul([4n*tr[0],24n*tr[1]+mu(ep,24n*tr[0])],m));
 const spin=mul(p('4'),p('.177'),z,p('.56'))[0];
 const cubic=C(mu(F[1]+mu(D('.000000041'),F[0]+F[1]),spin),46656n);
 const tau=tr[0],t2=mu(tau,tau),t3=mu(t2,tau);
 const tailPre=mu(m[0],10n*t2+21n*t3)+mu(b[0],5n*tau+16n*t2);
 const tail=C(mu(tailPre,mul(p('4'),p('.708'),z)[0]),46656n);
 // Add 1e-28 normalized quadrature, rounding and omitted mass allowance.
 if(cubic+tail+D('.0000000000000000000000000001')>=ef[j])throw Error('spin enclosure '+j);
 console.log(j, Number(cubic)/Number(Q),Number(tail)/Number(Q));
}
