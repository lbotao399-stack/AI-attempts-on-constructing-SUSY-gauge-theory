// Outward decimal brackets from both physical native cap replays; integer check for signs and separation.
const S=10n**70n;
function p(s){const neg=s[0]==="-";if(neg)s=s.slice(1);let [k,e="0"]=s.split("e"),[i,f=""]=k.split(".");return (neg?-1n:1n)*BigInt((i||"0")+f)*10n**BigInt(70+Number(e)-f.length);}
function box(u,e){return u.map(([a,b])=>[p(a+e),p(b+e)]);}
const bp=box([["-1.903260","-1.879371"],["-.468648","-.460795"],["2.473826","2.507491"],["1.004049","1.026234"],["-1.181871","-1.171598"],["-.498936","-.489854"]],"e-18");
const tp=box([["-3.657495","-3.635178"],["-.934638","-.927292"],["4.784331","4.815781"],["2.021676","2.042425"],["-2.272122","-2.262528"],["-.993533","-.985038"]],"e-18");
const bm=box([["-2.830009","-2.806105"],["-.697418","-.689568"],["3.694203","3.727886"],["1.503727","1.525905"],["-1.758448","-1.748166"],["-.742273","-.733194"]],"e-18");
const tm=box([["-4.583352","-4.561022"],["-1.161682","-1.154340"],["6.003708","6.035175"],["2.517614","2.538355"],["-2.848270","-2.838669"],["-1.235055","-1.226563"]],"e-18");
const wb=box([["1.459","1.624"],["-1.257","-1.194"],["2.219","2.384"],["-1.855","-1.792"]],"e-32");
const wt=box([["2.8366","2.9901"],["-2.2701","-2.2127"],["3.6020","3.7561"],["-2.8731","-2.8154"]],"e-32");
const e=p("1e-18"); // held-box score variation: 10^4 r², r=10^-11
const u=p("1.7e-14"),vlo=p(".97"),vhi=S;
const B=(e*(u+(u*vhi+vlo-1n)/vlo)+S-1n)/S; // actual row imbalance bound <3.5e-32
const W=((8n*u*B)*S+vlo**2n-1n)/(vlo**2n); // 4 product terms, factor 2
if(B>=p("3.5e-32")||W>=p("1e-44"))throw Error("outer bound");
const expand=(x,e)=>[x[0]-e,x[1]+e],sub=(a,b)=>[a[0]-b[1],a[1]-b[0]],sgn=x=>x[0]>0n?1:x[1]<0n?-1:0;
const dirs=[-1,-1,1,1,-1,-1];let checks=2;
for(const [a,b] of [[bp,tp],[bm,tm]])for(let j=0;j<6;j++){
 const middle=expand(a[j],B),whole=b[j],inner=expand(sub(whole,middle),B);
 if([middle,whole,inner].some(q=>sgn(q)!==dirs[j]))throw Error("lost a physical component sign");checks+=3;
}
for(let i=0;i<2;i++){
 const bpos=expand(wb[i],W),bneg=expand(wb[i+2],W),tpos=wt[i],tneg=wt[i+2];
 const abs=a=>i?[-a[1],-a[0]]:a;
 for(const [q,r] of [[bpos,bneg],[tpos,tneg]])if(5n*abs(r)[0]<=6n*abs(q)[1])throw Error("lost >20% comparison");else checks++;
 const ip=expand(sub(tpos,bpos),W),im=expand(sub(tneg,bneg),W);
 if([bpos,bneg,tpos,tneg,ip,im].some(q=>sgn(q)!==(i===0?1:-1)))throw Error("lost native Ward component sign");checks+=6;
}
console.log({checks,outerRow:Number(B)/1e70,outerWard:Number(W)/1e70});
